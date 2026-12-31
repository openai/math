module

public import OAI.NumberTheory.Langlands.Harmonic.CohomBase
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs

/-!
# Identification through degree N with total exterior algebra; stabilization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions
open Arena PTensor FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {n m : ℕ}
  {M N : Cutoff}

variable (N)

/-- All forms at once. -/
def formsB (n) : Legs n H →L[ℂ] H.B N n :=
  ∑ i, (H.formB N i).comp (Legs.proj ℂ i)

lemma formsB_apply (v) : H.formsB N n v = ∑ i, H.formB N i (v i) := by
  simp [formsB]

lemma formsB_single (i : Fin n) (v) :
    H.formsB N n (Legs.single ℂ i v) = H.formB N i v := by
  rw [formsB_apply, Fintype.sum_eq_single i]
  · simp [Legs.single_apply]
  · intro j hj; simp [Legs.single_apply,hj]

lemma formsB_generates (n) : Generates (H.formsB N n) where
  homog v := by
    rw [formsB_apply]
    exact ((H.B N n).gr.piece 1).sum_mem fun i _ => H.homog_formB N i _
  ind P closed one form :=
    (H.B_generates N).ind P closed one fun p => by
      simpa [formsB_single] using form (Legs.single ℂ p.1 p.2)

/-- Total truncation. -/
def toTotal (n) : (H.B N n).Hom (exterior (Legs n H) N) :=
  fromPow fun i => Exterior.map le_rfl (Legs.single ℂ i)

lemma toTotal_form (i : Fin n) (v) :
    H.toTotal N n (H.formB N i v) = Exterior.form _ N (Legs.single ℂ i v) := by
  simp [toTotal,formB]

lemma toTotal_forms (v) :
    H.toTotal N n (H.formsB N n v) = Exterior.form _ N v := by
  rw [formsB_apply,map_sum]
  simp_rw [toTotal_form, ← map_sum, Legs.sum_single]

/-- Send a total-truncated word back (through the degrees where it fits). -/
def ofTotal (M : Cutoff) (n) :
    exterior (Legs n H) M →L[ℂ] H.B N n :=
  Exterior.approximate M (H.formsB N n)

variable {N}

lemma ofTotal_pres :
    (exterior (Legs n H) M).gr.Pres (H.B N n).gr (H.ofTotal N M n) :=
  Exterior.approx_pres M _ (H.formsB_generates N n).homog

lemma ofTotal_word (l) (hl : l.length ≤ M.val) :
    H.ofTotal N M n (word (Exterior.form _ M) l) =
      word (H.formsB N n) l :=
  Exterior.approx_short M _ (H.formsB_generates N n).homog l hl

lemma of_toTotal {i : ℤ} {x} (hx : (H.B N n).gr.Homog i x)
    (hi : i ≤ N.val) :
    H.ofTotal N N n (H.toTotal N n x) = x := by
  refine (H.formsB_generates N n).of_homog hx (fun x => H.ofTotal N N n (H.toTotal N n x) = x)
    (isClosed_eq ((H.ofTotal N N n).continuous.comp (map_continuous _)) continuous_id')
    (by simp) ?_ (fun _ _ hx => by rw [map_smul,map_smul,hx])
    (fun _ _ hx hy => by rw [map_add,map_add,hx,hy])
  intro l hl; rw [SHom_word _ (H.toTotal_forms N), H.ofTotal_word _ (by omega)]

lemma to_ofTotal (x) :
    H.toTotal N n (H.ofTotal N N n x) = x := by
  induction x using (Exterior.generates (Legs n H) N).word_induction with
  | closed =>
    exact isClosed_eq ((map_continuous _).comp (H.ofTotal N N n).continuous) continuous_id'
  | pw l =>
    by_cases h : l.length ≤ N.val
    · rw [H.ofTotal_word _ h,SHom_word _ (H.toTotal_forms N)]
    · simp [(Exterior.eligible_form (Legs n H) N).nil l (by omega)]
  | smul _ _ hx => rw [map_smul,map_smul,hx]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]

/-- Further per-leg truncation. -/
abbrev shrinkB (h : M ≤ N) (n) :=
  H.pullB h (𝟙 (free _ n))

lemma shrinkB_forms (h : M ≤ N) (v) :
    H.shrinkB h n (H.formsB N n v) = H.formsB M n v := by
  simp [shrinkB,formsB_apply,pullB_form]

def growB (_h : M ≤ N) (n) :
    H.B M n →L[ℂ] H.B N n :=
  (H.ofTotal N M n).comp (H.toTotal M n).L

lemma growB_pres (h : M ≤ N) :
    (H.B M n).gr.Pres (H.B N n).gr (H.growB h n) :=
  fun _ _ hx => H.ofTotal_pres ((H.toTotal M n).homog hx)

lemma growB_word (h : M ≤ N) (l) (hl : l.length ≤ M.val) :
    H.growB h n (word (H.formsB M n) l) =
      word (H.formsB N n) l := by
  simp [growB, SHom_word _ (H.toTotal_forms M), H.ofTotal_word _ hl]

lemma grow_shrink (h : M ≤ N) {i : ℤ} {x} (hx : (H.B N n).gr.Homog i x)
    (hi : i ≤ M.val) :
    H.growB h n (H.shrinkB h n x) = x := by
  refine (H.formsB_generates N n).of_homog hx (fun x => H.growB h n (H.shrinkB h n x) = x)
    (isClosed_eq ((H.growB h n).continuous.comp (map_continuous _)) continuous_id')
    (by simp) ?_ (fun _ _ hx => by rw [map_smul,map_smul,hx])
    (fun _ _ hx hy => by rw [map_add,map_add,hx,hy])
  intro l hl; rw [SHom_word _ (H.shrinkB_forms h), H.growB_word _ _ (by omega)]

lemma shrink_grow (h : M ≤ N) {i : ℤ} {x} (hx : (H.B M n).gr.Homog i x)
    (hi : i ≤ M.val) :
    H.shrinkB h n (H.growB h n x) = x := by
  refine (H.formsB_generates M n).of_homog hx (fun x => H.shrinkB h n (H.growB h n x) = x)
    (isClosed_eq ((map_continuous _).comp (H.growB h n).continuous) continuous_id')
    (by simp) ?_ (fun _ _ hx => by rw [map_smul,map_smul,hx])
    (fun _ _ hx hy => by rw [map_add,map_add,hx,hy])
  intro l hl; rw [H.growB_word _ _ (by omega), SHom_word _ (H.shrinkB_forms h)]

end OAI.NumberTheory.Langlands.Harmonic
