module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Tableau
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lane.TollLane

/-! Axis compatibility between tableaux. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

namespace Skylift

variable {ν : I → Type} [∀ i, Fintype (ν i)] [∀ i, LinearOrder (ν i)]
variable {X Y : I → C} {A B : D}
variable (s : Skylift h κ X A) (t : Skylift h ν Y B)

open ED Code Torsion Marker Matrix
open scoped Space Classical

variable [TensorRightExact D]
variable {Λ : Type} {w v : Tree}
variable {c : ∀ i, Scene Λ w (X i)} {d : ∀ i, Scene Λ v (Y i)}
variable {e : ∀ i, Scene Λ (w.pair v) (X i ⊗ₒ Y i)}
variable (pairing : ∀ i, Scene.Pair (c i) (d i) (e i))
variable {l : (w.pair v).pos → Λ}
variable {p : Lane (w.pair v) → ℤ}
variable {Z Z' : D}

include pairing in
lemma bound_pair {a b u u' y z}
    (hy : s.Bound (Z:=Z) c (l ∘ Sum.inl) (p ∘ Lane.fst w v) a u y)
    (hz : t.Bound (Z:=Z') d (l ∘ Sum.inr) (p ∘ Lane.snd w v) b u' z) :
    (s.pair t).Bound e l p (a+b) (u+u') (fun x => y x ⊗ₐ z x) := by
  obtain ⟨r,hr,ey⟩ := hy; obtain ⟨r',hr',ez⟩ := hz
  refine ⟨fun x => r x ⊗ₐ r' x,fun x => ?_,?_⟩
  · simp_rw [fun i => (pairing i).slide]
    exact (hr x).tensor (hr' x)
  · simp only [tMap_seq_tMap]
    exact s.total_mul t (fun i => (pairing i).product p a u b u') ey ez


variable {τ : BaseToll Λ} [Space D]

def Idle (c : ∀ i, Scene Λ w (X i)) :=
  ∀ {Z} (y : Mor Z A) l, s.Bound c l 0 0 0 (fun _ => y)

omit [TensorRightExact D] [Space D] in
lemma idle [Space C] [LengthComplete C]
    [Phases] [Division] [TorsionData] [PhaseLaws] [UnaryLaws]
    (vc : ∀ i, Glass.Valid (wordToll τ w) (c i)) : s.Idle c := by
  intro _ y l
  refine ⟨fun _ => aid _,fun x => ?_,?_⟩
  · simp only [along,vp_zero,smul_zero,add_zero,fun i => ((vc i).slide l).same]
    exact s.goes_aid
  · simp only [Mor.seq_aid]
    intro z J _ e
    let t := probes c 0 0 0
    have h := (s.goes_lift s fun _ : J => s.goes_aid).sends (u:=fun _ => ⊤) (v:=samples t e)
      (fun i x _ => Tray.mem.mpr ⟨_, (vc i).aerial.constants x,fun j => (Tray.row_stack
        (fun _ => aid (X i)) j x).symm⟩)
    rw [land_top] at h
    exact ⟨_,h (show y z ∈ _ from trivial),fun j => (Tray.row_stack ..).trans (Mor.aid_apply _)⟩


variable [SpaceTensor D] [Phases] [Division] [TorsionData]
variable (ic : s.Idle c) (id : t.Idle d)

include pairing ic id in
lemma tested_axis {y : P → Mor Z A} {z : P → Mor Z' B} {a}
    (h : ((p ∘ Lane.snd w v) = 0 ∧ z = (fun _ => z 0) ∧
        s.Tested (wordToll τ w) c (l ∘ Sum.inl) (p ∘ Lane.fst w v) a y) ∨
      ((p ∘ Lane.fst w v) = 0 ∧ y = (fun _ => y 0) ∧
        t.Tested (wordToll τ v) d (l ∘ Sum.inr) (p ∘ Lane.snd w v) a z)) :
    (s.pair t).Tested (wordToll τ _) e l p a (fun x => y x ⊗ₐ z x) := by
  intro u g hg
  rw [(Lane.split τ l).deg_eq] at hg
  rcases h with ⟨hp,ez,ey⟩|⟨hp,ey,ez⟩
  · simp only [hp,deg,zero_dotProduct,add_zero] at hg
    rw [ez]
    simpa only [add_zero,smul_tMap] using
      s.bound_pair t pairing (l:=l) (p:=p) (ey u g hg) (b:=0) (u':=0) (z:=fun _ => z 0)
        (by rw [hp]; exact id _ _)
  · simp only [hp,deg,zero_dotProduct,zero_add] at hg
    rw [ey]
    simpa only [zero_add,tMap_smul] using
      s.bound_pair t pairing (l:=l) (p:=p) (a:=0) (u:=0) (y:=fun _ => y 0)
        (by rw [hp]; exact ic _ _) (ez u g hg)


variable [Fintype Λ]
variable {r : ∀ i, κ i → w.pos → Λ} {r' : ∀ i, ν i → v.pos → Λ}
variable {rt : ∀ i, κ i ×ₗ ν i → (w.pair v).pos → Λ}
variable {s t}

include pairing ic id in
lemma axis {F G H b b' bh}
    (ts : s.Tableau r (wordToll τ _) c b F)
    (tt : t.Tableau r' (wordToll τ _) d b' G)
    (tb : (s.pair t).Tableau rt (wordToll τ _) e bh H)
    (cell : ∀ l, (s.pair t).cell rt l =
      (s.cell r (l ∘ Sum.inl)).tensor (t.cell r' (l ∘ Sum.inr)))
    {f g}
    (axis : let a := p ∘ Lane.fst w v
            let b := p ∘ Lane.snd w v
            (a ≠ 0 ∧ b = 0 ∧ f = F a ∧ g = fun _ => aid B) ∨
            (b ≠ 0 ∧ a = 0 ∧ g = G b ∧ f = fun _ => aid A)) (x) :
    H p x = f x ⊗ₐ g x := by
  have hp : p ≠ 0 := by
    rintro rfl; exact axis.elim (fun u => u.1 rfl) (fun v => v.1 rfl)
  apply ((s.pair t).split rt).ext_mor_block
  intro l
  let j := (s.cell r (l ∘ Sum.inl))
  let k := (t.cell r' (l ∘ Sum.inr))
  let y := fun a => j.incl ≫ₐ f a
  let z := fun a => k.incl ≫ₐ g a

  obtain ⟨n,hs,ht,hb⟩ := ((Awning.up_final (wordToll τ w) (p ∘ Lane.fst w v)).and
    ((Awning.up_final (wordToll τ v) (p ∘ Lane.snd w v)).and
      (Awning.up_final (wordToll τ _) p))).exists
  have both : (∀ a, (y a).range ≤ j) ∧ (∀ a, (z a).range ≤ k) ∧
      y 0 = j.incl ∧ z 0 = k.incl ∧
      (s.pair t).Tested (wordToll τ _) e l p n (fun a => y a ⊗ₐ z a) := by
    rcases axis with ⟨ne,h,rfl,rfl⟩|⟨ne,h,rfl,rfl⟩
    · obtain ⟨ry,zy,ey⟩ := ts.ident (l ∘ Sum.inl) ne hs
      exact ⟨ry,by simp [z],zy,Mor.seq_aid _,
        s.tested_axis t pairing ic id (.inl ⟨h,rfl,ey⟩)⟩
    · obtain ⟨rz,zz,ez⟩ := tt.ident (l ∘ Sum.inr) ne ht
      exact ⟨by simp [y],rz,Mor.seq_aid _,zz,
        s.tested_axis t pairing ic id (.inr ⟨h,rfl,ez⟩)⟩
  obtain ⟨ry,rz,zy,zz,test⟩ := both
  have recov := (tb.read l hp hb (fun a => by
    rw [Mor.range_tensor,cell]; exact Sb.tensor_mono (ry a) (rz a))).mp test x
  rw [zy,zz] at recov
  change ∀ u, u ∈ (s.pair t).cell rt l → _
  rw [cell]
  rintro _ ⟨u,rfl⟩
  rw [←Mor.seq_apply,←Mor.seq_apply,←recov,tMap_seq_tMap]

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
