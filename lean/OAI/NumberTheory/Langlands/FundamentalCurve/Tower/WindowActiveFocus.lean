module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.UnaryFocus
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.BaseAmbient

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Active

attribute [local instance] Active.tower_valid Realization.atlas_valid
variable (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

variable {w u : NNReal} {f : Profile T.K}
open Ledger WireSys


variable (q : Nat.Primes)

@[instance_reducible]
def focusPath : Focus.Path (T.prod J) A.tapeWire (Profile T.K) where
  H := T.const y
  r := A.tape.mult
  rad w u := A.rad q w.property u.property
  k u := A.kernel y u.property
  focus u := (e.atlas A).label.source.focusing u 1

theorem focusPath_realized [FocusSlopeAPI] :
    (e.focusPath A q).Realized (F := e.F) e.emb where
  neutral := e.neutral_bundle
  clear := (e.clear_iff _).mpr
  pos := A.tapeValid.mult_pos
  wide := (A.ledgerOK y).mass
  ne := ((e.overTape A).realized q).ne
  cheap {u} hu ε he := by
    filter_upwards [(e.overTape A).cheap hu he] with f hf
    use f.mass
    change Focus.Cheap _ _ _ _ _ (e.cut (A.kernel y u.property f))
    rw [e.cut_kernel]
    exact hf

theorem focusPath_thin (x : (T.prod J).pred X) :
    (e.focusPath A q).Thin x (fun u => (A.ledger y).sections u x) := by
  intro ε he
  filter_upwards [(e.overTape A).thin q (e.liftUnary x) ε he] with u hu
  refine ⟨(A.ledgerOK y).sections_mem u x, ?_⟩
  filter_upwards [hu.2] with f hf
  have eq (a b : (T.prod J).pred (X ⊗ₒ (A.ledger y).T u)) :
      gap a b = gap (e.liftUnary.pair X _ a) (e.liftUnary.pair X _ b) := by
    rw [RankHom.gap_apply, EmbOver.pair_scale,one_mul]
  change gap _ (_ ⊔ (T.prod J).ten.lcyl X (A.kernel y u.property f)) ≤
    ((T.prod J).mass _ - rk (A.kernel y u.property f)) * ε
  erw [eq,e.lift_sections, SupHomClass.map_sup, EmbOver.pair_cyl, EmbOver.pair_lcyl,
    e.liftUnary.mass_eq, ← e.liftUnary.rk_app, lift_kernel]
  exact hf

end Active

theorem smooth_axis (T : Tower B) [T.Valid] (y : J) (x : T.unary.pred X) :
    ∃ u : ℕ → T.unary.pred X, Tendsto u atTop (𝓝 x) ∧
      ∀ n, ∃ k, T.SlopeLower y (T.axis y (u n)) k := by
  obtain ⟨p,tp,_,hp,e⟩ := T.smooth_exists y X
  have h (n) : ∃ z, T.axis y z = p n (T.axis y x) := by
    let g : Unit ↪ J := ⟨fun _ => y, fun _ _ _ => Subsingleton.elim ..⟩
    obtain ⟨r,hr⟩ : ∃ r, T.reindex g r = p n (T.axis y x) := by
      apply (T.reindex_iff ..).mpr
      intro i hi
      have hiy : i ≠ y := by rintro rfl; exact hi ⟨(),rfl⟩
      refine T.mem_const.mpr fun z => ?_
      rw [T.actAt_eq, ← e]
      · rw [T.act_axis_of_one (T.here_ne hiy.symm _)]
      · rw [T.here_ne hiy.symm]; simp
    obtain ⟨z,rfl⟩ := T.axis_surjective () r
    exact ⟨z, (T.reindex_axis g () z).symm.trans hr⟩
  choose u hu using h
  refine ⟨u, ?_, fun n => by rw [hu]; exact ⟨_,hp n _⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (tp (T.axis y x)) ε he] with n hn
  rwa [← (T.axis y).dist_app, hu]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
