module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Fabric
import all OAI.NumberTheory.Langlands.WeightMonodromy.Bell
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Enlarge

/-!
# Finite master properties

We use private lemmas from `Bell` in `pilots`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product

open ArithmeticGeometry.Langlands

open EN MT Thick Analysis.Langlands.Square _root_.NumberField _root_.MeasureTheory AddGroup Mesh

section Modulo

variable {G : Geo finiteKit} [Echo.Caliper G] {D : Type} [CommRing D]
  (P : Vox G D) (x : D)

private lemma finite_words (S : Type) [Finite S] : FG (FreeAbelianGroup S) := by
  have h := Set.finite_range (FreeAbelianGroup.of (α := S))
  refine ⟨h.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  refine top_unique ?_
  intro z hz
  clear hz
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem _
  | of s => exact AddSubgroup.subset_closure (Set.mem_range_self s)
  | neg _ ih => exact neg_mem ih
  | add _ _ ih ik => exact add_mem ih ik

private lemma modulo_iff : Modulo P x ↔ x • P = ⊥ := by
  constructor
  · intro h
    refine Vox.ext (fun {X} _ _ i => ?_)
    dsimp only
    rw [Vox.run_act, Vox.run_bot]
    refine Echo.ext (fun A q f => iff_of_true ?_ Echo.reads_bot)
    apply (h q ((AddMonoidHom.mulLeft x).comp i) f (0 : X →+ D) f ?_).mpr
    · rw [Vox.run_zero]
      exact Echo.reads_bot
    · intro a
      change x ∣ x * i (f a) - 0
      simp
  · intro hx A q X _ _ i f Y _ _ j g h
    choose z hz using h
    -- Use the mic on the alphabet generators (so divisibility at
    -- every value amounts to divisibility of the mic difference).
    have := finite_words A
    let I := i.comp (FreeAbelianGroup.lift f)
    let J := j.comp (FreeAbelianGroup.lift g)
    let Z := FreeAbelianGroup.lift z
    have eqn : I - J = (AddMonoidHom.mulLeft x).comp Z := by
      ext a
      simpa [I, J, Z] using hz a
    have kill : P.run (I - J) = ⊥ := by rw [eqn, ← Vox.run_act, hx, Vox.run_bot]
    have eq : P.run I = P.run J := by
      apply le_antisymm
      · simpa only [kill, bot_sup_eq, sub_add_cancel] using P.run_add (I - J) J
      · simpa only [kill, sup_bot_eq, sub_sub_cancel] using P.run_sub I (I - J)
    dsimp only [I, J] at eq
    rw [P.comp, P.comp] at eq
    simpa using Eq.to_iff (congrArg (fun E => E.Reads q FreeAbelianGroup.of) eq)

end Modulo

variable {p : ℕ} [Fact p.Prime] {K : GField} {B : Bank} {O : Optic B p .base}

private lemma reads_finset {G : Geo finiteKit} {D : Type} [AddCommGroup D]
    {A : Lab finiteKit} (q : State G A) (f : A → D) {ι : Type}
    (s : Finset ι) (P : ι → Echo G D) :
    (s.sup P).Reads q f ↔ ∀ i ∈ s, (P i).Reads q f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih => simp [ih]

open scoped Echo.Console

private lemma masters [BoxBranchAPI] [Echo.Console B] [O.OK]
    (R : Reed O) (σ : K →+* Cp p) : Masters R σ := by
  classical
  constructor
  · intro a x
    exact (BoxBranchAPI.branch _ _).dvd _
  · intro J n s hs a
    exact count_stamp J n hs a
  · intro J n t ht w f Q m
    have i : Piece p (fiber p J n w) :=
      ⟨measurableSet_Ico.inter ((stamp p J n).measurableSet_fiber w),
        Set.inter_subset_left⟩
    have h : Strip p f := i.strip MeasurableSet.univ _
    have d : R.Degree (word σ w 0) w.card := by simpa using R.degree_word σ w 0
    have k := (R.well K h).fibre_greatest (R.clef h d.play)
    refine ⟨h.toFrame, ?_, k, (R.well K h).wets k.1.1, ?_⟩
    · simp only [modulo_iff]
      exact k
    · refine (R.note_len i MeasurableSet.univ d t).trans ?_
      simp [max_eq_left ht, mul_comm]
  · intro A q f J n h
    have u : toMeasurable ω Set.univ = Set.univ :=
      Set.eq_univ_of_univ_subset (subset_toMeasurable _ _)
    simp only [Slots.ramp, Slots.step, Reed.compose, Reed.mosaic, Mosaic.assemble,
      reads_finset, Finset.mem_range, u]
    rfl

open Filter WChip

private lemma pilots (R : Reed O) : Pilots R := by
  intro n f hf X _ _ i k
  have h := (Bell.fit_late p Mode.base hf n).and (Bell.factor_late n i)
  rw [Bell.late, eventually_curry_iff] at h
  obtain ⟨j, hj, hk⟩ := (h.and (eventually_ge_atTop k)).exists
  obtain ⟨A, hA, r, hr⟩ := hj.exists
  refine ⟨j, A, r, ?_⟩
  intro g
  have step : ∀ x l, A.embed ((r x).coeff l) = Ball.proj p 1
      (Tilt.sharpInt ((AG.pfrobEquiv _ p ^ (-(j : ℤ))) ((i x).coeff l))) := by
    intro x l
    rw [← Stack.coeff_map, hr x, coeff_proj]
    rfl
  exact ⟨by exact_mod_cast hk, hA, step, R.pilot n hf A j hA i r step⟩

private lemma echoes (B : Bank) [Echo.Console B] : Echoes B.geo :=
  ⟨inferInstance, fun _ => Echo.len_eq_zero⟩

public theorem resultAux [InputAPI] [OpticAPI] [BoxBranchAPI]
    (console : ∀ B : Bank, B.OK → Echo.Console B) : Result := by
  intro P S ds hd v j hj C
  have : (makeBank C).OK := inferInstance
  have := console (makeBank C) inferInstance
  have law := OpticAPI.base C ((S.shop j).rated v hj)
  have := law.ok
  refine ⟨inferInstance, law, echoes (makeBank C), ?_⟩
  rw [hd v j hj]
  obtain ⟨R, e⟩ := makeJets_eq (makeOptic C) (Bell.build _)
  exact ⟨R, e, pilots R, fun σ => masters R σ⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product
