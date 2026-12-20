/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.Flags.Prox
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Arena.Pt
open NSA Growth

private theorem rewind {D : NSA.Obj} (f : (ℕˢ ×ᵢ D) ⟶ᵢ D) (n : ℕˢ) (x : D) :
    ∃ w : ℕˢ ⟶ᵢ D, w n = x ∧ ∀ i < n, w i = f (ipair i (w (i+1))) := by
  standardize
  let g (k : ℕ) := @Nat.rec (fun _ => D) x (fun j d => f (n-(j+1),d)) k
  refine ⟨fun i => g (n-i), ?_, ?_⟩
  · simp only [Nat.sub_self]; rfl
  · intro i hi
    dsimp only
    rw [show n-i = n-(i+1)+1 by omega]
    change f (n-(n-(i+1)+1),_) = _
    rw [show n-(n-(i+1)+1) = i by omega]

variable {g : Scale} {A : Arena g} {V : A.Obj} [A.BoxCompact]


theorem walk_in_box (b : ℕˢ → g.R) (pb : ∀ i, 0 ≤ b i) (n : ℕˢ)
    (f : ℕˢ → V.Pt → V.Pt)
    (stay : ∀ i < n, ∀ Z : V.Pt, Z.box (b (i+1)) → (f i Z).box (b i))
    (X : V.Pt) (bx : X.box (b n))
    (mn : g.Mod n)
    (hf : ∀ (J : NSA.Obj.{3}) (i : J → ℕˢ), Petit i → ∀ z : J → V.Pt,
      Richly z → Richly (fun j => f (i j) (z j)))
    (lb : Legal b := by legal) :
    ∃ Y : ℕˢ → V.Pt, Legal Y ∧ Y n = X ∧ ∀ i < n, Y i = f i (Y (i+1)) := by
  have cut : Petit (fun i => min i n) := by
    obtain ⟨k,e⟩ : ∃ k : ℕˢ ⟶ᵢ HFin (n+1), ∀ i, min i n = hval (k i) := by
      standardize; exact ⟨fun i => ⟨min i n,by omega⟩,fun _ => rfl⟩
    have := Scale.small_hFin (show g.Mod (n+1 : ℕˢ) by
      rw [show ((n+1 : ℕˢ) : ℝˢ) = n+1 by standardize; norm_cast]
      trop)
    simp only [e]; rich
  obtain ⟨m⟩ := minted_box_petit (fun _ => V) (fun i => b (min i n))
    (by rich) (by rich) (fun _ => pb _)
  let readY (i : ℕˢ) (t : m.T) := (m.get i t).val
  let y i t := f (min i n) (readY (i+1) t)
  let clipped i t := (y i t).clip (b (min i n))
  obtain ⟨_,⟨k,rfl⟩,e⟩ := m.lift (fun p : ℕˢ ×ᵢ m.T => ifst p)
    (fun p => ⟨clipped (ifst p) (isnd p),Pt.clip_box _ (pb _)⟩) (by rich) (by rich [@m.rich])
  have recstep i t : clipped i t = readY i (k (ipair i t)) := by
    have a p : clipped (ifst p) (isnd p) = readY (ifst p) (k p) :=
      congrArg Subtype.val (congrFun e p)
    simpa using a (ipair i t)
  obtain ⟨x,hx⟩ := m.surj n ⟨X,by simpa⟩
  obtain ⟨w,h,g⟩ := rewind k n x
  refine ⟨fun i => readY i (w i),by rich [m.legal_get],by simp only [h,readY,hx],?_⟩
  intro i hi
  dsimp only
  rw [g i hi,← recstep]
  unfold clipped y
  rw [min_eq_left hi.le]
  apply box.clip
  apply stay i hi
  have : (readY (i+1) (w (i+1))).box (b (min (i+1) n)) := (m.get (i+1) (w (i+1))).property
  rwa [min_eq_left (show i+1 ≤ n by standardize with hi; omega)] at this

structure March (X : V.Pt) (R Y : ℕˢ → V.Pt) (n : ℕˢ) : Prop where
  legal : Legal Y
  last : Y n = X
  step (i : ℕˢ) (hi : i < n) : Y i = Y (i+1) + R i

theorem march_exists (X : V.Pt) (R : ℕˢ → V.Pt)
    (n : ℕˢ) (mn : g.Mod (n : ℝˢ))
    (c : g.R) (pc : 0 ≤ c) (box : ∀ i < n, (R i).box c)
    (lr : Legal R := by legal) :
    ∃ Y, March X R Y n := by
  obtain ⟨a,pa,bx⟩ := X.exists_box
  let t (i : ℕˢ) : ℝˢ := (n-i:ℕˢ)
  have p i : 0 ≤ t i ∧ t i ≤ n := by unfold t; standardize; constructor <;> norm_cast <;> omega
  have m i : g.Mod (t i) := by rtrop [p i]
  let b i := a + c * g.res (t i)
  have lb : Legal b := by
    let e i := g.res (t i)
    have : Legal e := Scale.legal_res_of_mod (by unfold t; legal) m
    change Legal (fun i => a + c * e i); legal
  have bend : X.box (b n) := by
    have : t n = 0 := by unfold t; standardize; simp
    unfold b; rw [this]; simpa
  have step (i) (hi : i < n) (Z : V.Pt) (k : Z.box (b (i+1))) : (Z + R i).box (b i) := by
    have e : t i = t (i+1) + 1 := by unfold t; standardize with hi; norm_cast; omega
    rw [show b i = b (i+1) + c by xrtrop [m (i+1)] unfold [b]]
    exact k.add (box i hi)
  obtain ⟨Y,l,h,k⟩ := walk_in_box b (fun i => by unfold b; rtrop [p i])
    n (fun i Z => Z + R i) step X bend mn (by rich)
  exact ⟨_, l,h,k⟩

omit [A.BoxCompact]

private theorem climbWorst (f : ℕˢ → g.R) {i n : ℕˢ} (hi : i ≤ n) (mn : g.Mod n)
    {c : g.R} (pc : 0 ≤ c)
    (s : ∀ j, i ≤ j → j < n → f j ≤ f (j+1) + c)
    (lf : Legal f := by legal) :
    f i ≤ f n + g.res n * c := by
  have := Scale.small_hFin mn
  let t j := f (max i j)
  have e := (show Legal t by unfold t; legal).sum_step n
  rw [show t 0 = f i by unfold t; rw [max_eq_left (by standardize; omega)],
      show t n = f n by unfold t; rw [max_eq_right hi]] at e
  have a := Scale.sum_mono (I := HFin n) (f := fun _ => -c)
    (g := fun j => t (hval j + 1) - t (hval j)) (by legal) (by unfold t; legal) (fun j => by
      unfold t
      rcases lt_or_ge (hval j) i with p|p
      · rw [max_eq_left p.le,max_eq_left (by standardize with p; omega)]
        cash
      · rw [max_eq_right p,max_eq_right (by standardize with p; omega)]
        cash [s _ p (by standardize; exact j.isLt)])
  rw [e,Scale.sum_const,show hcard (HFin n) = n by standardize; simp] at a
  cash

variable {X : V.Pt} {R Y : ℕˢ → V.Pt} {i n : ℕˢ}

theorem March.distance (m : March X R Y n) (mn : g.Mod n)
    {c : g.R} (pc : 0 ≤ c) (cost : ∀ j < n, (R j).norm ≤ c)
    (hi : i ≤ n) :
    (Y i).d X ≤ g.res n * c := by
  have := m.legal
  have w := climbWorst (fun j => (Y j).d X) hi mn pc fun j _ jn => by
    rw [m.step j jn]
    exact (show (_ + R j).d X ≤ _ + (R j).norm by simpa using d_add (Y (j+1)) X (R j) 0).trans
      (add_le_add le_rfl (cost j jn))
  rwa [m.last,d_self,zero_add] at w

theorem March.quiet (m : March X R Y n) (mn : g.Mod n)
    (w : V.Aut) (hi : i ≤ n)
    (stay : ∀ j, i ≤ j → j < n → w (R j) = R j) :
    (Y i).d (w (Y i)) ≤ X.d (w X) := by
  have := m.legal
  have t := climbWorst (fun j => (Y j).d (w (Y j))) hi mn le_rfl fun j l u => by
    rw [m.step j u,w.embeds.add,stay j l u,add_zero]
    exact d_add_right ..
  rwa [m.last,mul_zero,add_zero] at t

end Arena.Pt
end OAI.NumberTheory.RankCircuits
