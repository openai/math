module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Casting
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Fuzz
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.ForwardAPI

/-!
# Implementing markers

Echo: the geometric projection of a script, defined from its meaning.
Any list of markers with auxiliary vectors independent in standard part
can be implemented. Realization choices don't affect the echo.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)


variable {κ ι m n : Type} [Fintype ι]

abbrev Free (x : m → c.StemVec ι) : Prop :=
  LinearIndependent ℂ (coast ∘ x)

@[simp] theorem free_constant (x : m → Vec ι) :
    c.Free (fun j ↦ c.constant (x j)) ↔ LinearIndependent ℂ x := Iff.rfl

variable [Fintype m] [DecidableEq ι]

theorem rig (b : Ori) {x : m → c.StemVec ι} (hx : c.Free x) :
    ∃ (e : m ↪ ι) (F : Sail c.all ι), ∀ j, (face F b).val.col (e j) = x j := by
  have h := hx.fintype_card_le_finrank
  rw [finrank_euclideanSpace] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨F,hF⟩ := exists_sail e hx
  exact ⟨e, face F b, by simpa using hF⟩

variable [hc : Fact c.Valid] [Thermal] [Fintype κ] [Fintype n]
  (l : ι → ℕ) (R T : c.Keys κ) (b : Ori)
  (v : m → c.Mark κ) (w : n → c.Mark κ)
  {x : m → c.StemVec ι} {y : n → c.StemVec ι}

theorem perform {e : m ↪ ι} {P : c.patterns m} (hp : c.Voices R b P v)
    {F : Sail c.all ι} {g : c.Peek ι} (hg : c.Sees g F)
    (hx : ∀ j, (face F b).val.col (e j) = x j) :
    (Script.mk e P g).Means R b (fun j ↦ (v j,x j)) := by
  simp only [← hx]
  exact (Script.mk e P g).means_pin b hp hg

theorem exists_script (hx : c.Free x) :
    ∃ p : c.Script ι m, p.Means R b (fun j ↦ (v j,x j)) := by
  obtain ⟨e,F,hx⟩ := c.rig b hx
  obtain ⟨_,hf⟩ := exists_cast F
  exact ⟨_,c.perform R b v (c.recipe_voices ..) (c.sees_cast hf) hx⟩

def echo (x : m → c.StemVec ι) : Tits (c.Space l) :=
  Classical.epsilon fun ξ ↦ ∃ p : c.Script ι m,
    p.Means R b (fun j ↦ (v j,x j)) ∧ ξ = p.project b l

variable [Fuzz]

section
variable {c R b v}

theorem Script.Means.echo {p : c.Script ι m}
    (hp : p.Means R b (fun j ↦ (v j,x j))) :
    c.echo l R b v x = p.project b l := by
  obtain ⟨q,hq,h⟩ : ∃ q : c.Script ι m,
      q.Means R b (fun j ↦ (v j,x j)) ∧ c.echo l R b v x = q.project b l :=
    Classical.epsilon_spec (show ∃ ξ, ∃ q : c.Script ι m,
      q.Means R b (fun j ↦ (v j,x j)) ∧ ξ = q.project b l from ⟨_,p,hp,rfl⟩)
  exact h.trans (hq.unique l hp)

end

theorem echo_speed (hx : c.Free x) :
    dist (c.echo l R b v x) 0 ^ 2 = Fintype.card m := by
  obtain ⟨p,hp⟩ := c.exists_script R b v hx
  rw [hp.echo, p.speed]

theorem echo_sub (hx : c.Free x) (hy : c.Free y)
    (h : c.Sublist (fun j ↦ (v j,x j)) (fun j ↦ (w j,y j))) :
    Fintype.card m ≤ pairing (c.echo l R b v x) (c.echo l R b w y) := by
  obtain ⟨p,hp⟩ := c.exists_script R b v hx
  obtain ⟨q,hq⟩ := c.exists_script R b w hy
  rw [hp.echo, hq.echo]
  exact hp.sublist l hq h

theorem echo_eq (hx : c.Free x) (hy : c.Free y)
    (h : c.Sublist (fun j ↦ (v j,x j)) (fun j ↦ (w j,y j)))
    (hle : Fintype.card n ≤ Fintype.card m) :
    c.echo l R b v x = c.echo l R b w y := by
  obtain ⟨p,hp⟩ := c.exists_script R b v hx
  obtain ⟨q,hq⟩ := c.exists_script R b w hy
  rw [hp.echo, hq.echo]
  exact hp.unique_of_sublist l hq h hle

theorem echo_cross (hx : c.Free x) (hy : c.Free y)
    (h : c.CutAcross R T (fun j ↦ (v j,x j)) (fun j ↦ (w j,y j))) :
    0 ≤ pairing (c.echo l R .low v x) (c.echo l T .high w y) := by
  obtain ⟨p,hp⟩ := c.exists_script R .low v hx
  obtain ⟨q,hq⟩ := c.exists_script T .high w hy
  rw [hp.echo, hq.echo]
  exact hp.cross l hq h

theorem echo_normal (hx : c.Free x) :
    c.Normal (Fintype.card m) (c.echo l R b v x) := by
  obtain ⟨p,hp⟩ := c.exists_script R b v hx
  rw [hp.echo]
  exact ⟨_,p.rep b l,hc.out.eventually.mono fun _ hi ↦ p.law_film b hi⟩

private def single (i : ι) : Fin 1 ↪ ι :=
  ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim ..⟩

theorem echo_iid (v w : c.Mark κ) (y z : c.StemVec ι) (h : c.Free ![y,z]) :
    c.IID
      (c.echo l R b (m := Fin 1) (fun _ ↦ v) (fun _ ↦ y))
      (c.echo l R b (m := Fin 1) (fun _ ↦ w) (fun _ ↦ z)) := by

  obtain ⟨e,F,hF⟩ := c.rig b h
  obtain ⟨f,hf⟩ := exists_cast F
  let g := c.peekFrame f
  let p := Script.mk (single (e 0)) (c.recipe R (fun _ ↦ v)) g
  let q := Script.mk (single (e 1)) (c.recipe R (fun _ ↦ w)) g
  have hp : p.Means R b (fun _ ↦ (v,y)) :=
    c.perform R b _ (c.recipe_voices ..) (c.sees_cast hf) (fun _ ↦ hF 0)
  have hq : q.Means R b (fun _ ↦ (w,z)) :=
    c.perform R b _ (c.recipe_voices ..) (c.sees_cast hf) (fun _ ↦ hF 1)
  rw [hp.echo, hq.echo]
  refine ⟨_,_,p.rep b l,q.rep b l, hc.out.eventually.mono fun i hi ↦ ?_⟩
  rw [p.pairLaw_film q b b hi]
  · simp
  · intro j
    apply Port.Apart.post
    exact Pattern.main_apart _ _ _ _ _ (fun _ _ ↦ e.injective.ne zero_ne_one)

theorem echo_read {r : c.Row} {v : c.Mark κ}
    (h : c.Utters R b r v) (s : Sensor ι) :
    c.Rep (c.reading b r s)
      (c.echo l R b (m := Fin 1) (fun _ ↦ v) (fun _ ↦ c.constant (s.vec b))) := by
  rw [(c.means_sensor h s).echo]
  refine Script.rep_of _ _ _ (hc.out.eventually.mono fun i hi ↦ ?_)
  have := hi.ready.W_nontrivial
  exact congrArg _ (funext fun _ ↦ c.score_sensor _ _ _ _ hi.ready.climate)

theorem echo_sheet (r : m → c.Row) (h : ∀ j, c.Utters R b (r j) (v j)) (e : m ↪ ι) :
    c.Rep (fun i ↦ (c.d i).T.draw
        (fun j ↦ (c.d i).sheet b (fun k ↦ r k ⟨i,j⟩) e))
      (c.echo l R b v (fun j ↦ c.constant (axis (e j)))) := by
  let p := c.enact r e (fun _ ↦ .refl _)
  have hp : p.Means R b (fun j ↦ (v j, c.constant (axis (e j)))) := by
    refine c.perform _ _ _ (c.explicit_voices h) c.sees_id (fun j ↦ ?_)
    rw [show face (1 : Sail c.all ι) b = 1 by cases b <;> simp [face]]
    funext i
    change _ = algebraMap ℂ c.J (axis (e j) i)
    simp [axis, Matrix.one_apply]
  rw [hp.echo]
  apply Script.rep_of
  refine Filter.Eventually.of_forall (fun i ↦ congrArg _ (funext fun j ↦ ?_))
  rw [score_enact]
  exact (c.d i).S.run_refl _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
