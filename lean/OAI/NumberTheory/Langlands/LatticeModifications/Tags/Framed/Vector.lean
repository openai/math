module

public import OAI.NumberTheory.Langlands.LatticeModifications.DataBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Square

/-!
# Panel vectors in raw rings

At a panel, measure a first-order perturbation by matching the
outgoing lattice against the central frame modified by a cell
change, through a test ideal. For example this is exactly what a
perturbed whole string gives if the previous panel lattice remains
aligned through that depth. Transfer of these readings between
matched presentations on a short collar is `Step.rim` applied to a
pre-frame transition matrix.

Here we work without assuming a valuation. A reading for normalization
element `a` lives modulo the colon by `a` of the (test ideal + tag);
for Witt tags this gives the asserted short precision.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

open Gauge Profile
open scoped Matrix

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {P : Profile n E} {D : Tags P A R}

/-- Frame immediately before the panel step. -/
noncomputable def lead (x : D.Framed) (i : P.Panel) :=
  x.prev i * Gauge.map (algebraMap A R) (x.data.before i)

/-- A reading through ideal `J` for the panel, relative to `x`. -/
def Feels (x : D.Framed) (i : P.Panel) (J : Ideal R) (y : D.String)
    (v : (P.step i).UpperIdx → A) : Prop :=
  Coset.Close J (Coset.mk A
    (x.lead i * Gauge.map (algebraMap A R) ((P.step i).upper v) *
      (P.step i).diag (D.z i))) (y.post i)

variable {x x' : D.Framed} {i : P.Panel} {J : Ideal R} {y y' : D.String}
  {v v' : (P.step i).UpperIdx → A} {p : ℝ}
  {g : Gauge (P.size i) (P.Factors i) A}

lemma post_lead (x : D.Framed) (i : P.Panel) :
    x.string.post i = Coset.mk A (x.lead i * (P.step i).diag (D.z i)) := by
  rw [string_post,post_eq]; rfl

lemma lead_pre (x : D.Framed) (i : P.Panel) :
    Coset.mk A (x.lead i) = x.string.prev i := by
  rw [lead,Coset.mk_mul_map,string_prev]

lemma feels_zero_iff :
    x.Feels i J y 0 ↔ Coset.Close J (x.string.post i) (y.post i) := by
  rw [Feels,Step.upper_zero,map_one,mul_one,post_lead]

/-- Transition in panel readings. Price of precision:
`π : A → S` can be any reading map vanishing on the
colon of the test-plus-tag ideal. -/
lemma Feels.transfer {a t : A} (hz : algebraMap A R t = (D.z i).val)
    (h : x.Feels i J y (a • v)) (h' : x'.Feels i J y' (a • v'))
    (hg : Congr J (x'.lead i * Gauge.map (algebraMap A R) g) (x.lead i))
    (hx : Coset.Close J (x.string.post i) (x'.string.post i))
    (hy : Coset.Close J (y.post i) (y'.post i))
    (ha : a*a ∈ J.comap (algebraMap A R) ⊔ Ideal.span {t})
    {S : Type} [CommRing S] (π : A →+* S)
    (hp : ∀ b, a*b ∈ J.comap (algebraMap A R) ⊔ Ideal.span {t} → π b = 0) :
    π ∘ v' = (P.step i).rim (Gauge.map π g) *ᵥ (π ∘ v) := by
  rw [← Step.map_rim]
  rw [post_lead, post_lead] at hx
  unfold Feels at h h'
  funext j
  have k := hp _ (Step.through_square hz hg hx.symm v' v
    (h'.trans (hy.symm.trans h.symm)) _ le_sup_left
    (show t ∈ _ by exact (show Ideal.span {t} ≤ _ from le_sup_right) (Ideal.subset_span rfl)) ha j)
  rw [map_sub,sub_eq_zero] at k
  rw [Function.comp_apply,k]
  simp [Matrix.mulVec,dotProduct]

lemma Feels.down (h : x.Feels i J y v) {K : Ideal R} (le : J ≤ K) : x.Feels i K y v :=
  Coset.Close.mono h le

lemma Feels.transport (h : x.Feels i J y v)
    (k : Coset.Close J (y.post i) (y'.post i)) :
    x.Feels i J y' v :=
  Coset.Close.trans h k

/-- A test stays below the predecessor bound. -/
def Under (I : ℝ → Ideal R) (d : P.BoxIdx → ℝ)
    (J : Ideal R) : P.Panel → Prop
  | .inl i => I (d (.inl i.castSucc)) ≤ J
  | .inr _ => True

variable {I : ℝ → Ideal R} {d : P.BoxIdx → ℝ} {z : P.SliceIdx → A}

lemma Box.prev (c : Box I d x x') (h : D.DepthOK I p)
    (hd : Native p d) (u : Under I d J i) :
    Congr J (x.prev i) (x'.prev i) := by
  cases i with
  | inl j => exact (c.latFrame h hd j.castSucc).mono u
  | inr _ => exact Congr.refl _ (1 : Gauge _ _ R)

lemma perturb_lead (h : D.DepthOK I p) (hd : Native p d)
    (hz : InBox (fun t => (I t).comap (algebraMap A R)) d z)
    (u : Under I d J i) :
    Congr J (x.lead i *
      Gauge.map (algebraMap A R) ((P.step i).upper (fun j => z ⟨i,j⟩)))
      ((x.perturb I z).lead i) := by
  rw [lead,lead,mul_assoc,perturb_data h hd _ hz,VertexData.before_shift,map_mul]
  exact ((perturb_box h hd x hz).prev h hd u).mul (.refl ..)

/-- Perturbations realize their readings. -/
lemma feels_perturb (h : D.DepthOK I p) (hd : Native p d)
    (hz : InBox (fun t => (I t).comap (algebraMap A R)) d z)
    (u : Under I d J i) :
    x.Feels i J (x.perturb I z).string (fun j => z ⟨i,j⟩) := by
  rw [Feels,post_lead]
  exact Coset.close_mk_of_congr ((perturb_lead h hd hz u).mul (.refl ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed
