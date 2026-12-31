module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Print
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Isolate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Stipend
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Exposure

/-!
# Selection stage

From a typical layer configuration, reconstruct the final tower and
scene, with the required accuracy and affordability.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {s : Signal} {L : ℝ}
    {B C : Box L} {p : Nat.Primes} {d : ℝ} {j : ℤ} {q : Probe L}
variable {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
variable {w : Paint r Trial} {T : Layer A → ℕ → SlotTape R L Trial} {c : r.Config}

variable {k : ℕ} {τ : Layer A → Measure (Outcome k)} {σ : Measure Trial}
    {ν : Measure (Outcome k)} {f : ℕ → ℕ}
    {I : Type} {u : UFrame I} {π : I → Layer A}
    {a : Chart u (fun i => w.law (π i)) σ}
    {S : Arith} {Q : PrimePlaces S} {t : ℕ → SlotTape S L Trial}

section
open scoped symmDiff

variable (h : ∀ l, SlotTower P s.good (T l) (w.law l))
    (pr : Tendsto π u.f c.layers)
    (g : SlotTower Q s.good t σ)
    (pnt : ∀ n, Print a (fun _ => P) Q s.good (fun i => T (π i) n) (t n))
    (pay : Stipend a.toAtlas w T c q)
include pr g pnt pay


private theorem sides {n} (hr : RatBox B) (hb : B.mass < (t n).width)
    {x} (hx : MeasurableSet x) (ε) (he : 0 < ε) :
    ∃ M, ∀ᶠ z : ℤ in (q.innerU : Filter ℤ),
      (t n).Offer (B.shift (-(z : ℝ))) x ε ε ∧
      (t n).Offer (B.shift z) x ε (M * Real.exp z) := by
  have := a.target
  obtain ⟨y,hy,ys⟩ := a.toAtlas.approx σ hx (div_pos (half_pos he) B.mass_pos)
  obtain ⟨M,_,e⟩ := pay.marker n hr (hb.trans_eq (g.width _)) y hy _ (half_pos he)
  refine ⟨M,?_⟩
  filter_upwards [e] with z hz
  have helper (r d) (h : ∀ᶠ l in c.layers, (T l n).Offer (B.shift r) y (ε/2) d) :
      (t n).Offer (B.shift r) x ε d := by
    have lt : (B.shift r).mass < _ := (mass_shift ..).trans_lt hb
    have e' := (pnt n).offer lt hy (pr.eventually h)
    refine ((g.valid n).offer_move lt (a.meas hy) hx e').mono ?_ le_rfl
    rw [g.mult,mass_shift]
    linarith [(lt_div_iff₀ B.mass_pos).mp ys]
  exact ⟨(helper _ _ (hz.mono fun _ z => z.1)).mono le_rfl (half_lt_self he).le,
    helper _ _ (hz.mono fun _ z => z.2)⟩


include h
private theorem cheap (n : ℕ) : (t n).Cheap σ q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hr hb ε he
    filter_upwards [pay.scalar n hr (hb.trans_eq (g.width _)) ε he] with z hz
    exact (pnt n).paid ((mass_shift ..).trans_le hb.le) (pr.eventually hz)
  · intro B x hr hb hx ε he
    obtain ⟨_,e⟩ := sides pr g pnt pay hr hb hx ε he
    exact e.mono fun _ z => z.1
  · intro B x hr hb hx ε he
    obtain ⟨M,e⟩ := sides pr g pnt pay hr hb hx ε he
    exact ⟨M,e.mono fun _ z => z.2⟩
  intro x hx ε he
  have := a.target
  have N : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨y,hy,ys⟩ := a.toAtlas.approx σ hx (div_pos (half_pos he) N)
  filter_upwards [pay.eff n y hy _ (half_pos he),
    pay.valid.mass.eventually_lt_const (g.valid n).width_pos] with i e lt
  let d := ((t n).base.rank * σ.real x + ε) * q.beta i
  have lim : (n + 1) * σ.real y + ε/2 < (t n).base.rank * σ.real x + ε := by
    rw [(g.valid n).rank,g.width,g.mult,one_mul]
    have b := diff_bound σ y x
    rw [Real.dist_eq] at b
    linarith only [(lt_div_iff₀ N).mp ys, mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans b) N.le]

  have at_y : (t n).Offer (q.high i) y (ε/2 * (q.high i).mass) d := by
    apply (pnt n).offer lt hy
    have z := (((a.converges hy).const_mul ((n:ℝ)+1)).add_const (ε/2)).eventually_lt_const lim
    filter_upwards [pr.eventually e,z] with j ej zj
    refine SlotTape.Offer.mono ej le_rfl (mul_le_mul_of_nonneg_right ?_ (q.beta_pos i).le)
    rw [((h _).valid n).rank,(h _).width,(h _).mult,one_mul]
    exact zj.le
  refine ((g.valid n).offer_move lt (a.meas hy) hx at_y).mono ?_ le_rfl
  rw [g.mult,one_mul]
  have b : σ.real (y ∆ x) ≤ ε/2 := ys.le.trans
    ((div_le_self (half_pos he).le) (by simp))
  linarith only [mul_le_mul_of_nonneg_left b (q.high i).mass_pos.le]


private theorem final (z : Exposure P s T τ c f)
    (iso : Isolation s w τ a.toAtlas c σ ν) : HasFinale s Q := by
  refine ⟨_,q,t,σ,k,ν,f,g,pay.valid,cheap h pr g pnt pay,iso.square,iso.scene,iso.iid,z.tends,?_,?_⟩
  · intro ε he
    filter_upwards [z.sky ε he] with n hn
    by_contra! gt
    obtain ⟨_,hi,lo⟩ := (hn.and (Paint.open_lower iso.lim (isOpen_bad ..) gt)).exists
    exact lo.not_ge hi
  · intro n p j B C d ht ε he
    have read l : (T l n).Reads s.good p j B C d := by
      have eq := ((h l).width n).trans (g.width n).symm
      exact ⟨ht.toLens,ht.mem,ht.src.trans_eq eq.symm,ht.tgt.trans_eq eq.symm⟩
    exact (z.lens n p j B C d read ε he).mono fun _ e =>
      (pnt n).lens ht (isOpen_error ..) (pr.eventually e)
end

public theorem select [Stock] [CanPrint] : Select := by
  intro D _ s A _ _ r w hs scene towers
  have := Stock.excess D
  obtain ⟨k,τ,g⟩ := scene
  obtain ⟨L,q,T,h⟩ := towers
  obtain ⟨a,ha⟩ := atlas_exists
  obtain ⟨c,⟨σ,ν,iso⟩,⟨f,z⟩,q',pay⟩ :=
    ((g.isolate hs ha).and ((exposing g h (Stock.places D _)).and (h.stipend a ha))).exists

  let e : UFrame _ := ⟨c.layer⟩
  let v := e.prod UFrame.omega
  have pr : Tendsto Prod.fst v.f c.layers := (e.prodFst UFrame.omega).tendsto'
  let chart : Chart v (fun i => w.law i.1) σ :=
    ⟨a,fun _ => inferInstance,iso.prob,fun hx => (iso.chart hx).comp pr⟩
  have album (n : ℕ) : Album chart (fun _ => D.P) s.good (n+1) (fun i => T i.1 n) := by
    refine ⟨fun _ => (h.tower _).valid _,fun _ => (h.tower _).width _,
      fun _ => (h.tower _).mult _,?_⟩
    intro B hr hb x hx ε he
    obtain ⟨M,b,_⟩ := pay.marker n hr hb x hx ε he
    exact ⟨M,pr.eventually b⟩
  obtain ⟨D',ok,t',g',prints⟩ := CanPrint.produce chart (fun i => h.tower i.1) album
  exact ⟨D',ok,final h.tower pr g' prints pay z iso⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
