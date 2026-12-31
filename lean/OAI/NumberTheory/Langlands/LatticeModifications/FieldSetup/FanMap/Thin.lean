module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Vacuum
import OAI.NumberTheory.Langlands.Patch
import OAI.NumberTheory.Langlands.Remit
import OAI.NumberTheory.Langlands.GeoOne

/-!
# Narrowing the fan tile

We can take the weight of the front × an arbitrarily small compact
open × away, and have the **same** center input after normalization.
This is at MarkCH, even before the making step.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG

namespace FieldSetup.FanMap

open Topology.Langlands

open Set MGL Wall MulOpposite

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} [HaveLocale]
  (s : S.FanMap) (l : S.Scope p)

/-- Front × V × away. -/
def thinPanel (V : Subgroup l.J) : Set (l.setting Unit).D :=
  letI := l.action
  {d | ∃ j ∈ V, ∃ x ∈ s.front, l.geometry.Blur (op j • x) (d ())}

variable {V : Subgroup l.J} (co : IsCO V) (le : V ≤ l.unitK)

include co le in
lemma small_thin :
    letI := (l.setting Unit).action
    s.thinPanel l V ∈ (l.setting Unit).plaques.small := by
  let := l.action
  let t := (s.cart l).narrow V le
  have e : s.thinPanel l V = (· ()) ⁻¹' t.land :=
    Set.ext fun _ => t.mem_land.symm
  rw [e]
  exact l.geometry_OK.one_small.mpr
    ((l.geometry_OK.matches.small _).mpr (t.small_land l.geometry_OK co))


private abbrev box (V : Subgroup l.J) : Subgroup (l.roster Unit).JAll :=
  Subgroup.pi univ (fun _ => V)

include co le in
private lemma thin_coin :
    letI := (l.setting Unit).action
    (l.setting Unit).plaques.Coin (box l V) (l.roster Unit).JBox (s.thinPanel l V) := by
  let := (l.setting Unit).action
  let := l.action
  refine ⟨s.small_thin l co le, fun j hj => ?_, fun j hj => disjoint_left.mpr ?_⟩
  · ext d
    let t := (s.cart l).narrow V le
    exact t.mem_land.symm.trans (((t.fixed_land l.geometry_OK).memFD (hj () trivial) (d ())).trans
      t.mem_land)
  · rintro d ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    have a : (s.cart l).At (d ()) x := ⟨le hx,ex⟩
    have e : x * j () = y :=
      (a.smul l.geometry_OK (hj.1 () trivial)).unique ⟨le hy,ey⟩
    rw [← e] at hy
    exact hj.2 (fun _ _ => (V.mul_mem_cancel_left hx).mp hy)

include le in
private lemma flood_thin :
    letI := (l.setting Unit).action
    Plaques.flood (l.roster Unit).JBox (s.thinPanel l V) = s.panel l := by
  let := l.action
  let := (l.setting Unit).action
  ext d
  rw [Plaques.mem_flood]
  have e (d) : d ∈ s.panel l ↔ ∃ j, (s.cart l).At (d ()) j := by
    unfold panel
    rw [← cart_land s l]
    exact (s.cart l).mem_land
  constructor
  · rintro ⟨j,hj,x,hx,ex⟩
    exact ((s.fixed_panel l).memFD hj _).mp ((e _).mpr ⟨x,le hx,ex⟩)
  · rw [e d]
    rintro ⟨x,a⟩
    have h := l.unitK.inv_mem a.1
    exact ⟨fun _ => x⁻¹, fun _ _ => h, x * x⁻¹, by simp,(a.smul l.geometry_OK h).2⟩

open _root_.MeasureTheory

section
variable {R : Roster} [Subsingleton R.I] [Nonempty R.I] [R.Valid]
  [ChowBM R.k] [Biv (Space R.k)] [PostmarkAPI R.p R.k R.n R.E]
  (D : Setting R)

omit [HaveLocale] in
private lemma std_flood {W} (co : IsCO W) (le : W ≤ R.JBox)
    {b} (hb : D.plaques.Coin W R.JBox b)
    {B} (e : Plaques.flood R.JBox b = B) (h : B ∈ D.plaques.small) :
    MarkCH.std D.wtRep (D.plaques.chip h) =
    MarkCH.std D.wtRep ((R.Haar.real W : ℂ)⁻¹ • D.plaques.chip hb.small) := by
  subst B
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (fun f => ?_)
  rw [map_sub,sub_eq_zero,map_smul,map_smul]
  obtain ⟨c,hc,rat⟩ := Plaques.flood_act_sum R.Haar R.JBox_co co le hb
  have inv : (R.Haar.real W : ℂ)⁻¹ = c := by
    apply inv_eq_of_mul_eq_one_left
    exact_mod_cast hc.symm.trans (by simp [measureReal_def,R.haar_JBox])
  rw [inv]
  apply rat (f.comp (MarkCH.std D.wtRep))
  intro j hj
  let i : R.I := Classical.choice inferInstance
  have e : j = R.wtDiag (j i) := funext (fun k => congrArg j (Subsingleton.elim k i))
  rw [e]
  exact congrArg f (MarkCH.std_invariant D.wtRep (hj i trivial) _)

end

theorem std_thin [ChowBM l.ground.k] [Biv (Space l.ground.k)]
    [PostmarkAPI p l.ground.k S.n S.Emb] :
    letI := (l.setting Unit).action
    MarkCH.std (l.setting Unit).wtRep ((l.setting Unit).plaques.chip (s.small_panel l)) =
      MarkCH.std (l.setting Unit).wtRep
        ((l.ground.Haar.real V : ℂ)⁻¹ • (l.setting Unit).plaques.chip (s.small_thin l co le)) := by
  let := (l.setting Unit).action
  have vol : (l.roster Unit).Haar (box l V) = l.ground.Haar V := by
    change (Measure.pi (fun _ : Unit => l.ground.Haar)) (univ.pi (fun _ => (V : Set l.J))) = _
    rw [Measure.pi_pi]
    simp
  rw [measureReal_def, ← vol]
  apply std_flood _ _ _ (s.thin_coin l co le) (s.flood_thin l le)
  · constructor
    · exact isCompact_univ_pi fun _ => co.isCompact
    · exact isOpen_set_pi finite_univ fun _ _ => co.isOpen
  · exact fun _ h i hi => le (h i hi)

end FieldSetup.FanMap

end OAI.NumberTheory.Langlands.LatticeModifications
