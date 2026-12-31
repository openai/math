module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Rename
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio

/-!
# Single-block compatibility

Same measured program as for the block when taking a singleton tree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Duration EN

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

namespace Trial

variable (a : Trial w) (D : a.I → ℝ) (b : w.B)

abbrev physical : a.Times := fun b => time (a.r b) D

/-- Allowed physical duration as in ordinary Pressure implies lengthy. -/
lemma lengthy_of_allowed (h : ∀ b, (studio ((w.key b).setup S) f p).Allowed
    (a.r b) (w.badges b) a.U.f ⟨a.W,D⟩) :
    a.Lengthy (a.physical D) := by
  intro b
  rcases (h b).long with h|h
  · exact (long _ _ _ _ h).flexible (a.valid_r b) (.of_forall a.positive)
  · refine ⟨?_, h.ratio⟩
    exact h.pos.mono fun i hi _ _ => div_pos hi (by positivity)

variable [Subsingleton w.B]

omit [HaveSys] in
lemma singleton : ({b} : Finset w.B) = Finset.univ :=
  Finset.ext fun _ => iff_of_true (Finset.mem_singleton.mpr (Subsingleton.elim ..))
    (Finset.mem_univ _)

def leaf (b : w.B) : w.Tree :=
  Eq.rec (motive := fun s _ => Duration.Tree s) (.single b) (singleton b)

/-- Forget all but block b. -/
def identify (i : a.I) : a.Pose i ≃ a.Part b i :=
  letI : Unique w.B := ⟨⟨b⟩, fun _ => Subsingleton.elim ..⟩
  Equiv.piUnique _

omit [HaveSys] in
lemma volume : w.volume = (w.word b).volume := by
  rw [Piece.volume, ← singleton b, Finset.prod_singleton]

lemma leaf_act (τ : a.Times) (i : a.I) :
    ∃ e : (f.lift.row 1 (a.partLab R i b)).Iso (f.lift.row 1 (a.lab R i)),
      ∀ x, a.rect f (leaf b) τ i x = (B.prime p).system.act e (a.block f τ i x b) := by
  suffices ∀ (s) (eq : {b} = s),
      ∃ e : (f.lift.row 1 (a.partLab R i b)).Iso (f.lift.row 1 (stack (a.partLab R i) s)),
        ∀ x, fold (reg f) (a.block f τ i x) (eq ▸ Tree.single b) =
          (B.prime p).system.act e (a.block f τ i x b) from this _ (singleton b)
  rintro _ rfl
  exact ⟨_, fun x => by rw [fold]⟩

abbrev reprice (g : Price a.Pose) : Price (a.Part b) :=
  fun x => g ⟨x.1,(a.identify b x.1).symm x.2⟩

abbrev resample (z : Sample a.Pose) : Sample (a.Part b) :=
  fun i => (z i).map (a.identify b i).toEmbedding

lemma offer_leaf (τ : a.Times) (i : a.I) :
    ∃ e : (f.lift.row 1 (a.partLab R i b)).Iso (f.lift.row 1 (a.lab R i)),
      ∀ g z, a.offer f (leaf b) τ g z i = (B.prime p).system.act e
        (Duration.offer f (a.r b) (w.badges b) (τ b) (a.reprice b g) (a.resample b z) i) := by
  obtain ⟨e, eq⟩ := a.leaf_act f b τ i
  refine ⟨e,fun g z => ?_⟩
  rw [offer, Duration.offer, choosePile_map ((B.prime p).system.act e)
      (LMS.act_sup _ _) (LMS.act_shift _ _),
    LMS.act_zero]
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [choosePile_le, choosePile_le]
  simp only [resample, Finset.forall_mem_map, Function.comp_apply,
    Equiv.coe_toEmbedding, reprice, Equiv.symm_apply_apply, eq]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Compare the two assay statements on this single block, using the
same word, data, bank. Only difference: renaming the poses. -/
theorem compatible [Complete B.R] :
    Compatible (a.identify b)
      (a.assay f (leaf b) (a.physical D))
      ((studio ((w.key b).setup S) f p).assay
        (a.r b) (w.badges b) (a.bank b) ⟨a.W,D⟩) := by
  have scale : a.scale f = Duration.unit f (a.r b) (w.badges b) := by
    funext i
    rw [Trial.scale, Trial.unit, ← singleton b, Finset.prod_singleton]
  refine ⟨rfl, ?_, scale, rfl, ?_, ?_, ?_⟩
  · funext i
    change a.mass i = _
    rw [mass, ← singleton b, Finset.prod_singleton]; rfl
  · exact fun _ _ => ⟨fun h => h b, fun h c => by rw [Subsingleton.elim c b]; exact h⟩
  · intro g z
    funext i k
    obtain ⟨e, eq⟩ := a.offer_leaf f b (a.physical D) i
    rw [studio_total]
    dsimp only [assay, eval]
    rw [eq, (Duration.offer_good ..).rep_act, ← k.system.act_zero e, LMS.gap_act, scale]
    rfl
  · intro g h u z
    funext i k
    obtain ⟨e, eq⟩ := a.offer_leaf f b (a.physical D) i
    rw [studio_gap]
    dsimp only [assay, eval]
    rw [eq, eq, (Duration.offer_good ..).rep_act, (Duration.offer_good ..).rep_act,
      ← LMS.act_shift, LMS.gap_act, scale]
    rfl

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
