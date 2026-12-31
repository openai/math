module

public import OAI.NumberTheory.Langlands.LocalAssembly.LubinNorm
public import OAI.NumberTheory.Langlands.LocalAssembly.Concrete
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.ZHat.Pow

/-!
# Identifying the chain limit in the nonarchimedean case
-/

public section
noncomputable section

open Function Topology

namespace OAI.NumberTheory.Langlands.LocalAssembly

open Langlands

open Langlands.WeilAtlas Langlands.LocalWeil

variable [CFT.LocalFormation] {K : LObj} [IsUltrametricDist K]
  {B : LObj} {T : Atlas P B} {a : Arrow B K}
  {D : Type} [Group D] [TopologicalSpace D] (p : Pin T a D)

theorem ord_na (x : D) (w : LocalWeil K) (h : p.gal x = toGalois K w) :
    ordHom K (p.cl x) = degree K w := by
  apply Multiplicative.toAdd.injective
  apply Int.cast_injective (α := ZHat)
  rw [← degree_compat, h, degree_toGalois]

theorem time_na (x : D) (w : LocalWeil K) (h : p.gal x = toGalois K w) :
    localTime K (p.cl x) = ntime K w := by
  apply Multiplicative.toAdd.injective
  rw [ntime_apply_na, ← ord_na p x w h, localTime_apply,
    coe_modulus_eq_zpow (Units.ne_zero _), Real.log_zpow, Int.cast_neg, neg_mul, neg_neg]
  rfl

private theorem lift_na (w : LocalWeil K) : ∃ x, p.gal x = toGalois K w := by
  let d (x : D) := (ordHom K (p.cl x)).toAdd
  obtain ⟨y, hy⟩ := ((ordHom_surjective K).comp p.surjective) (Multiplicative.ofAdd 1)
  change ordHom K (p.cl y) = _ at hy
  let V := p.cl ⁻¹' (unitFiltration K 0 : Set Kˣ)
  have hV : IsClosed (p.gal '' V) :=
    ((p.proper.isCompact_preimage (isCompact_unitFiltration K 0)).image p.gal.continuous).isClosed
  have ha (σ) : σ / ZHat.pow (p.gal y) (AbsGal.degree K σ) ∈ p.gal '' V := by
    induction σ using p.dense.induction_on with
    | hp =>
      exact hV.preimage (continuous_id.div' ((ZHat.pow (p.gal y)).continuous.comp (AbsGal.degree K).continuous))
    | ih x =>
      refine ⟨x / y ^ d x, (mem_zero _).mpr ?_, ?_⟩
      · change (ordHom K _).toAdd = 0
        rw [map_div, map_div, map_zpow, map_zpow, hy]
        simp [d]
      · rw [map_div, map_zpow,
          show AbsGal.degree K (p.gal x) = Multiplicative.ofAdd ((d x : ℤ) : ZHat) from
            Multiplicative.toAdd.injective (degree_compat p x),
          ZHat.pow_intCast]
  obtain ⟨x, -, hx⟩ := ha (toGalois K w)
  refine ⟨x * y ^ (degree K w).toAdd, ?_⟩
  rw [map_mul, map_zpow, hx, show AbsGal.degree K (toGalois K w) =
    Multiplicative.ofAdd ((degree K w).toAdd : ZHat) from
    Multiplicative.toAdd.injective (degree_toGalois w), ZHat.pow_intCast, div_mul_cancel]

theorem injective_na (T : Atlas P K) : Injective T.gal := by
  rw [injective_iff_map_eq_one T.gal]
  intro w hw
  apply T.C.separated
  intro n
  refine ⟨(congrArg _ hw).trans (map_one _), ?_⟩
  let f := (T.f n).toArrow
  let q := T.root.res f
  have := (f.base.ultra_iff f.good).mp ‹IsUltrametricDist K›
  let v : T.root.over f := ⟨w, show T.gal w ∈ f.range from hw.symm ▸ f.range.one_mem⟩
  have hv : q.gal v = 1 := f.injective_galMap f.fin
    ((T.root.gal_res f v).trans (hw.trans (map_one _).symm))
  have hi : q.incl v = w := T.root.incl_res f v
  have hc := one_kernel q v hv
  rw [q.cl_stage (n := n) f.comp_id, hi] at hc
  exact hc

omit [IsUltrametricDist K] in
private theorem emb_na (inj : Injective p.gal) :
    IsClosedEmbedding (fun x => (p.gal x, localTime K (p.cl x))) := by
  let f x := (p.gal x, localTime K (p.cl x))
  have : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  have hf : IsProperMap f := isProperMap_of_comp_of_t2
    (p.gal.continuous.prodMk ((localTime K).continuous.comp p.cl.continuous))
    continuous_snd ((isProperMap_localTime K).comp p.proper)
  rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  exact ⟨hf.continuous, fun _ _ h => inj (congrArg Prod.fst h), hf.isClosedMap⟩

theorem concrete_na (T : Atlas P K) : Nonempty (Concrete T (.id K)) := by
  choose i hi using lift_na T.root
  change ∀ w, T.gal (i w) = _ at hi
  have inj := injective_na T
  have e : IsClosedEmbedding i := by
    apply IsClosedEmbedding.of_comp (emb_na T.root inj).isEmbedding
    rw [show (fun x => (T.root.gal x, localTime K (T.root.cl x))) ∘ i =
        fun w => (toGalois K w, ntime K w) from
      funext (fun w => Prod.ext (hi w) (time_na T.root _ w (hi w)))]
    exact isClosedEmbedding_toGalois_ntime K
  have one : i 1 = 1 := inj (by rw [hi, map_one, map_one])
  have mul (x y) : i (x * y) = i x * i y := inj (by rw [hi, map_mul, map_mul, hi, hi])
  refine ⟨⟨⟨⟨⟨i, one⟩, mul⟩, e.continuous⟩, e, ?_, ?_⟩⟩
  · intro w
    exact (hi w).trans (ClosureHom.id_galMap_apply _).symm
  · intro x _
    obtain ⟨w, hw, -⟩ := exists_lift_na (T.gal x) _ (degree_compat T.root x)
    exact ⟨w, inj ((hi w).trans hw)⟩

theorem legit_na (p : Concrete T a) : p.Legit where
  criterion b := by
    constructor
    · intro h
      ext w : 1
      exact unique p.pin b.toMonoidHom
        (fun x => (h.ord x).trans (ord_na p.pin x x rfl).symm)
        (fun f => h.norm f.toClosureHom (cf f)) w
    · rintro rfl
      exact {
        ord w := ord_na p.pin w w rfl
        norm := by
          intro _ L _ _ f hf w hw
          let g : Arrow K (pack L) := ⟨f, hf⟩
          exact (p.pin.norm_group g).ge ⟨w, hw, rfl⟩
        complex := fun {h} => (not_isArch K h).elim
        real := fun {h} => (not_isArch K h).elim
        conj := fun {h} => (not_isArch K h).elim }
  time w := time_na p.pin w w rfl

theorem available_na (T : Atlas P K) {L} (f : Arrow K L) : Available T f := by
  have := (f.base.ultra_iff f.good).mp ‹IsUltrametricDist K›
  obtain ⟨p⟩ := concrete_na T
  exact ⟨p, legit_na _, legit_na _⟩

end OAI.NumberTheory.Langlands.LocalAssembly
