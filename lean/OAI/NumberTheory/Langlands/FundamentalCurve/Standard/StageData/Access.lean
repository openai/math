module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Fission
public import OAI.NumberTheory.Langlands.FundamentalCurve.Door
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.CurveSpectrum

/-!
# Doubling a division witness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData
open Shadow PrimeSpectrum

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W} {d : Model k P}
  {E : Nat.Primes → Type} {D : StageData E A d}

private theorem cancel {R : Type} [Ring R] {x y z u : R}
    (r : x*y = z) (s : y*x = z) (hx : Commute x u) (hz : Commute z u) :
    Commute (y*z) u := by
  have t : y*z = z*y := by rw [← r, ← mul_assoc, s, r]
  calc
    _ = y * u * z := by rw [mul_assoc, hz.eq, mul_assoc]
    _ = z * u * y := by
      rw [← r, ← mul_assoc, mul_assoc y u, ← hx.eq, ← mul_assoc, s, r]
    _ = _ := by rw [hz.eq, mul_assoc, ← t]

theorem square {S} (h : D.Good) {x z} {y}
    (i : D.OK S y) (r : D.read S x * y = D.read S z) (s : y * D.read S x = D.read S z) :
    x ∣ z^2 := by
  classical
  obtain ⟨u,hu⟩ := x.cover
  obtain ⟨v,hv⟩ := z.cover
  obtain ⟨k,hk⟩ := d.cover y
  let w := u ∪ v ∪ k
  let B := D.stage S
  have hx : x ∈ B.word w :=
    B.word_mono (Finset.subset_union_left.trans Finset.subset_union_left) hu
  have hz : z ∈ B.word w :=
    B.word_mono (Finset.subset_union_right.trans Finset.subset_union_left) hv
  obtain ⟨f,t⟩ := h.tracks (w := w) i (d.mono Finset.subset_union_right hk)
  have tx := D.tracks S hx
  have tz := D.tracks S hz
  have eq {g} (hg : g ∈ B.bg w) (e : D.origin S g = D.read S z) :
      g = B.values z :=
    ((D.bg ..).mp hg).ext (e.symm ▸ tz)
  have r' := eq (mul_mem tx.bg t.bg)
    (show _ * D.origin S f = _ from t.origin.symm ▸ r)
  have s' := eq (mul_mem t.bg tx.bg)
    (show D.origin S f * _ = _ from t.origin.symm ▸ s)
  have o : B.Obs w (f * B.values z) := by
    refine ⟨mul_mem t.bg tz.bg, fun a _ _ probe => ?_⟩
    exact cancel (congrFun r' a) (congrFun s' a)
      (Stage.Obs.accept hx a _ _ probe) (Stage.Obs.accept hz a _ _ probe)
  refine ⟨o.chart,D.injective S ?_⟩
  rw [sq,map_mul,map_mul]
  change _ = _ * (D.origin S f * D.read S z)
  rw [t.origin, ← mul_assoc, r]

variable {R : G.Region}

local notation "s" => D.sc.restrict R
local notation "ρ" => AlgHom.toRingHom (D.read Set.univ)

theorem access (c : D.circles.Total R) (h : D.Good) : Scores.Access (s) ρ where
  strict := strict c
  reaches t r t' :=
    (basicOpen_le_basicOpen_iff ..).mpr ⟨2,
      Ideal.mem_span_singleton.mpr (square h (okOfStrict c t) r t')⟩

open Sites Filter

/-- At chart level, the p-mark is cut out by a door. Only the support and
positive depth along p matter. -/
def Candle (R : G.Region) (U : Nat.Primes → D.complete.stack.Patch) : Prop :=
  ∀ p, ∃ x : D.complete.Chart, (U p).on D.complete.origin = basicOpen x ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : R.arena.Pt, D.circles.over p (A.inc q.val) →
      δ ≤ (D.sc.restrict R).depth q ((D.read Set.univ) x)

abbrev Lives (D : StageData E A d) (R : G.Region) (S : Retained) :=
  {q : R.ground.Pt | ∃ p ∈ S, D.circles.over p (A.inc q.val)}

variable [A.Top] [D.sc.Regular] (c : D.circles.Total R)
  {S : Retained} {U : Nat.Primes → D.complete.stack.Patch}
  (ca : Candle R U)
include c ca

private theorem supplies (V : D.complete.stack.Patch) (meet : ∀ p ∈ S, U p ⊔ V = ⊤) :
    Scores.Supplies (s) ρ (D.Lives R S) (V.on D.complete.origin) := by
  let B := D.complete
  rintro q ⟨p,hp,m⟩ i
  obtain ⟨x,e,δ,pos,h⟩ := ca p
  have z : (s).tan q (ρ x) = 0 :=
    (s).tan_eq_zero (strict c x).rat ((EReal.coe_pos.mpr pos).trans_le (h q m))
  have full : Ideal.span {x} ⊔ V.radical B.origin = ⊤ := by
    rw [← affD_eq_top_iff, affD_sup, affD_span_singleton, ← e, V.affD_radical]
    exact congrArg (fun w => w.on B.origin) (meet p hp)
  obtain ⟨_,xw,v,hv,one⟩ := Submodule.mem_sup.mp
    (show (1 : B.Chart) ∈ _ from full.symm ▸ Submodule.mem_top)
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp xw
  have t (u : B.Chart) : (s).StrictAt q (ρ u) := (strict c u).strictAt q
  have id : (s).tan q (ρ v) = 1 := by
    rw [← (s).tan_one q, ← (ρ).map_one, ← one, map_add, (s).tan_add (t _) (t _),
      map_mul, (s).mul.tan (t _) (t _), z, zero_mul, zero_add]
  obtain ⟨f,no⟩ := B.row_avoiding _ (Pool.finite_small i)
  obtain ⟨a,ha⟩ := v.cover
  refine ⟨a.map f.emb,B.rowMap f v, Finset.disjoint_right.mpr ?_,
    (D.tracks _ (B.rowMap_mem ha f)).mem, ?_, ?_⟩
  · intro u hu
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hu
    exact no j
  · have : ρ (B.rowMap f v) = d.move (B.rowMove f) (ρ v) := B.read_rowMap f v _
    change IsUnit ((s).tan q _)
    rw [this, ((s).pres_move _).tan (t _), id, map_one]
    exact isUnit_one
  · have base := basicOpen_le_affD hv
    rw [V.affD_radical] at base
    change _ ≤ V.on B.origin
    rw [← V.map (B.recordChart.step f), B.recordChart.base_step]
    let g := B.recordChart.act f
    change basicOpen (coeff g v) ≤ _
    rw [← preimage_basicOpen]
    exact fun _ h => base h
open Topology

/-- If the open meets all marked closed loci in S (i.e. contains them),
it can't be locally principal except where it's already the whole
deleted stage. Here localization is at just one chart prime, the point
at which we conclude membership. -/
theorem ignite (g : D.Good)
    [Scores.Torch d (s)] [(s).LongView] [(s).Compactifies]
    (ne : (D.Lives R S).Nonempty) (co : Sᶜ.Finite)
    (V : D.complete.stack.Patch) (meet : ∀ p ∈ S, U p ⊔ V = ⊤)
    {t : PrimeSpectrum D.complete.Chart}
    (keep : ∀ p ∉ S, t ∈ (U p).on D.complete.origin)
    {a b} (ht : t ∈ basicOpen a)
    (pr : basicOpen a ⊓ V.on D.complete.origin = basicOpen a ⊓ basicOpen b) :
    t ∈ V.on D.complete.origin := by
  choose x e t₀ using (show Candle R U from ca)
  let z := ∏ p ∈ co.toFinset, x p
  have inD : t ∈ basicOpen (z * a) := by
    rw [basicOpen_mul]
    exact ⟨t.asIdeal.primeCompl.prod_mem (fun p hp =>
      show t ∈ basicOpen (x p) from e p ▸ keep p (co.mem_toFinset.mp hp)), ht⟩
  have access := access c g
  have cold : Scores.Cold (s) ρ (D.Lives R S) z := by
    intro q hq
    obtain ⟨p,m⟩ := c.covers q
    obtain ⟨δ,pos,d⟩ := t₀ p
    have hd : x p ∣ z :=
      Finset.dvd_prod_of_mem x (co.mem_toFinset.mpr (fun h => hq ⟨p,h,m⟩))
    obtain ⟨u,hu⟩ := hd
    refine ⟨δ,pos, ((c.openFiber p).eventually_mem m).mono fun r hr => ?_⟩
    rw [hu,map_mul]
    exact ((d r hr).trans (le_add_of_nonneg_right ((access.strict u).ok _))).trans
      ((s).mul.depth _ (access.strict _).rat (access.strict u).rat)
  have l : basicOpen (z * a) ≤ basicOpen b := by
    have : (s).Regular :=
      ⟨fun {_} hx => (Scores.Regular.cont («s» := D.sc) hx).comp
        (f := fun x : R.ground.Pt × ℝ => (x.1.val,x.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun _ ht => Scores.StrictAt.of_restrict ht)⟩
    refine Scores.dissolve access Function.surjective_id continuous_id tendsto_id
      (supplies c ca V meet) ne (cold.mul access a) ?_
    rw [basicOpen_mul, inf_assoc, pr]
    exact inf_le_right.trans inf_le_right
  have both : t ∈ basicOpen a ⊓ basicOpen b := ⟨ht,l inD⟩
  rw [← pr] at both
  exact both.2

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData
