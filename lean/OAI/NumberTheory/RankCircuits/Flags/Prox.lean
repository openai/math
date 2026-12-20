/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Tariff
public import OAI.NumberTheory.RankCircuits.Flags.Covered
public import OAI.NumberTheory.RankCircuits.Rich.Box

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo Tally
set_option synthInstance.maxSize 1024

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- Box optimizer property in families. Wrapper around BoxStock,
like HX.Compact is a wrapper around FullStock. -/
class BoxCompact (A : Arena g) : Prop extends BoxStock A where

theorem detectable_pt {I : NSA.Obj} (v : I → A.Obj) (lv : Legal v) :
    Detectable g (fun i => (v i).Pt) :=
  ⟨fun _ => Pt.d, by legal, fun _ => Pt.d_eq_zero⟩

theorem Pt.bounded_pin {I : NSA.Obj} [Testable I]
    {v : I → A.Obj} {X : ∀ i, Pin → (v i).Pt}
    (lv : Legal v) (lX : Legal X) :
    ∃ b, 0 ≤ b ∧ ∀ i j, (X i j).box b := by
  have h j := Pt.bounded (x := fun i => X i j) lv (by legal)
  obtain ⟨a,p,h₁⟩ := h .a
  obtain ⟨b,_,h₂⟩ := h .b
  obtain ⟨c,_,h₃⟩ := h .c
  refine ⟨max a (max b c), by cash, fun i j => ?_⟩
  cases j
  · exact (h₁ _).mono (by cash)
  · exact (h₂ _).mono (by cash)
  · exact (h₃ _).mono (by cash)

@[rich] theorem twoway_E {I : NSA.Obj} {w : I → Weights}
    {f : I → Pin → g.R} (hw : IsInternal w) (hf : ∀ j, TwoWay (fun i => f i j)) :
    TwoWay (fun i => (w i).E (f i)) := by
  have a i : g.Mod (w i).a := by trop
  have b i : g.Mod (w i).b := by trop
  have c i : g.Mod (w i).c := by trop
  have fa := hf .a
  have fb := hf .b
  have fc := hf .c
  unfold Weights.E; rich

@[rich] theorem twoway_fid {I : NSA.Obj.{3}} {v : I → A.Obj} {w : I → Weights}
    {x : ∀ i, Pin → (v i).Pt} {y : ∀ i, (v i).Pt}
    (hw : IsInternal w) (hx : ∀ j, Richly (fun i => x i j)) (hy : Richly y) :
    TwoWay (fun i => fid (w i) (x i) (y i)) := by unfold fid; rich

theorem fid_clip (w : Weights) (X : Pin → V.Pt) (Y : V.Pt)
    {a : g.R} (h : ∀ i, (X i).box a) :
    fid w X (Y.clip a) ≤ fid w X Y := by
  unfold fid; focus_sum; intro i
  have d := Y.d_clip (X i) a
  rw [(h i).clip] at d
  cash

namespace Loss
variable [A.BoxCompact]

private theorem exists_prox_many {I : NSA.Obj} [Testable I]
    (v : I → A.Obj) (l : ∀ i, Loss (v i)) (w : I → Weights)
    (x : ∀ i, Pin → (v i).Pt)
    (lv : Legal v) (ll : Legal l) (lw : Legal w) (lx : Legal x) :
    ∃ y : ∀ i, (v i).Pt, Legal y ∧
      ∀ i, (l i).tariff.Best (w i) (x i) (y i) (l i (y i)) := by
  obtain ⟨a,p,b⟩ := Pt.bounded_pin lv lx
  obtain ⟨y,ly,k⟩ := (stocked_box v (fun _ => a) lv (by legal) (fun _ => p)).min
    (fun i Y => l i Y + fid (w i) (x i) Y) (by rich)
  refine ⟨fun i => y i,by legal,fun i => ⟨rfl,?_⟩⟩
  rintro Z _ rfl
  exact (k i ⟨Z.clip a,Z.clip_box p⟩).trans (add_le_add ((l i).clip ..) (fid_clip _ _ _ (b i)))

variable (L : Loss V) (w : Weights) (X : Pin → V.Pt)

theorem exists_prox : ∃ Y, L.tariff.Best w X Y (L Y) :=
  have : Testable (★(Unit)) := ⟨by standardize; infer_instance, 0, by standardize; simp⟩
  let ⟨_,_,h⟩ := exists_prox_many (fun _ : ★(Unit) => V) (fun _ => L) (fun _ => w)
    (fun _ => X) (by legal) (by legal) (by legal) (by legal)
  ⟨_,h ★(())⟩

@[irreducible] def prox := (exists_prox L w X).choose

theorem prox_best : L.tariff.Best w X (L.prox w X) (L (L.prox w X)) := by
  rw [prox]; exact (exists_prox L w X).choose_spec

theorem stable : Stable w (L.prox w) := Stable.of_best (L.prox_best w)

theorem gap (Y : V.Pt) :
    L (L.prox w X) + fid w X (L.prox w X) + (L.prox w X).d Y ^ 2/2 ≤ L Y + fid w X Y :=
  (L.prox_best w X).gap rfl

theorem prox_le (Y : V.Pt) :
    L (L.prox w X) + fid w X (L.prox w X) ≤ L Y + fid w X Y :=
  (L.prox_best w X).le rfl

theorem prox_eq (Y : V.Pt)
    (h : L Y + fid w X Y ≤ L (L.prox w X) + fid w X (L.prox w X)) :
    L.prox w X = Y := by
  rw [← Pt.d_eq_zero]
  cash [L.gap w X Y]

@[legal] theorem legal_prox :
    Legal (fun (v : A.Obj) (l : Loss v) (u : Weights) => l.prox u) := by
  legal_intro I v hv l hl u hu x hx
  obtain ⟨y,ly,h⟩ := exists_prox_many v l u x (by legal) (by legal) (by legal) (by legal)
  rw [show (fun i => (l i).prox (u i) (x i)) = y from funext (fun i =>
    (((l i).prox_best ..).unique (h i)).1)]
  legal

@[simp] theorem prox_const (a : g.R) : L.prox w (fun _ => V.const a) = V.const a :=
  (L.stable w).const _

@[simp] theorem prox_zero : L.prox w (fun _ => 0) = 0 := (L.stable w).zero

theorem map_prox {B : Arena g} [B.BoxCompact] {U : B.Obj} (M : Loss U)
    (i : V.Iso U) (e : ∀ Y, M (i Y) = L Y) :
    i (L.prox w X) = M.prox w (fun j => i (X j)) := by
  symm
  apply prox_eq
  generalize M.prox .. = Z
  obtain ⟨Y,rfl⟩ := i.bijective.2 Z
  simpa [fid,e] using L.prox_le w X Y

theorem commute (i : V.Aut) (e : ∀ Y, L (i Y) = L Y) :
    i (L.prox w X) = L.prox w (fun j => i (X j)) :=
  L.map_prox w X L i e

/-- With no loss and only two inputs: the point on the segment. -/
theorem zero_two (t : ℝˢ) (h) :
    (0 : Loss V).prox (.two t h) X = (X .a).seg (X .b) (g.res t) := by
  have p : 0 ≤ g.res t := by rtrop
  have q : g.res t ≤ 1 := by rtrop
  apply prox_eq
  generalize (0 : Loss V).prox .. = Y
  simp only [zero_apply,zero_add,fid,Weights.E_two,Pt.d_seg_start _ _ p q,Pt.d_seg_end _ _ p q]
  have b := Pt.d_seg_sq (X .a) (X .b) Y p q
  rw [(X .a).d_comm Y,(X .b).d_comm Y] at b
  cash

end Loss
end OAI.NumberTheory.RankCircuits.Arena
