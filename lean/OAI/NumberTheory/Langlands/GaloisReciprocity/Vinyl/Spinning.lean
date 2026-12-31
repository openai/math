module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardAPI
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Have
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Needle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig.Response
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.MeasureTheory.Langlands.HaarProb
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Transport
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig.Marker
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# The Galois orbit fills the labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

open MeasureTheory.Langlands
open Table Finale Fwd Function Set _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology

/-- Artin horizon in a one-unit bin. -/
def BinLaw : Prop :=
  ∀ (B : Base) [B.Valid] (F : GField) (U : Set Nat.Primes), U ∈ cofinite →
    ∀ f : F.G → ℝ,
      Tendsto (fun n => ∑ p ∈ primesIn U 0 1 n, weightP p *
        ∫ e, f ((B.artin F).h p e) ∂(B.P.place p).law)
        atTop (𝓝 (∫ x, f x ∂haarProb F.G))

open scoped Classical

variable {A : Type}

private theorem factor (b : AbsGal ℚ → A) (lc : IsLocallyConstant b)
    (cancel : ∀ g x y, b (g*x) = b (g*y) ↔ b x = b y) :
    ∃ (F : GField) (a : F.G → A), ∀ x, a (F.proj x) = b x := by
  obtain ⟨H, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (lc {b 1}) rfl
  let F := GField.fixed H.toOpenSubgroup H.isNormal'
  choose s hs using F.surjective_proj
  refine ⟨F, b ∘ s, fun x => ?_⟩
  have e : F.proj (x⁻¹ * s (F.proj x)) = 1 := by simp [hs]
  rw [F.proj_eq_one, GField.U_fixed] at e
  rw [comp_apply, ← cancel x⁻¹, inv_mul_cancel]
  exact h e

private def pen (x y : A) : ℝ := if y = x then 1 else 0

private theorem total [Fintype A] {G : Type} [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ]
    (a : G → A) : ∑ x : A, ∫ g, pen x (a g) ∂μ = 1 := by
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp [pen]

variable (g : Gig) (hp : Perfect g.song)

private theorem pen_mean (x : g.A) :
    ∫ y, pen x y ∂g.σ = rk (g.song.x.atom x) := by
  rw [← g.σ_atom, ← integral_indicator_one (g.ms _)]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp [pen, indicator])

private theorem nib :
    ∃ f : ℂ → ℝ, Continuous f ∧ ∀ x y, f (g.K x y) = pen x y := by
  let := Fintype.ofFinite g.R
  let z (a : g.R) : ℂ := g.gram.code a
  refine ⟨fun w => ∏ a, dist w (z a) / dist 1 (z a), by fun_prop, fun x y => ?_⟩
  rw [Gig.K, g.gram.gram, pen]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h.symm]
    exact Finset.prod_eq_one fun a _ =>
      div_self (dist_ne_zero.mpr (Ne.symm (by simp [z, g.gram.ne])))
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact Finset.prod_eq_zero (Finset.mem_univ (g.song.k x y)) (by simp [z])

include hp

private theorem reaches (F : GField) (a : F.G → g.A)
    (cancel : ∀ t x y, a (t*x) = a (t*y) ↔ a x = a y)
    (rate : ∫ s, pen (a 1) (a s) ∂haarProb F.G = rk (g.song.x.atom (a 1))) :
    Surjective a := by
  have of_mem (x : g.A) (hx : x ∈ range a) :
      ∫ s, pen x (a s) ∂haarProb F.G = ∫ y, pen x y ∂g.σ := by
    obtain ⟨t,rfl⟩ := hx
    rw [pen_mean, hp.uniform (a t) (a 1), ← rate,
      ← integral_mul_left_eq_self (fun s => pen (a t) (a s)) t]
    have e (s) : a (t*s) = a t ↔ a s = a 1 := by simpa using cancel t s 1
    simp [pen, e]
  have of_not (x : g.A) (hx : x ∉ range a) :
      ∫ s, pen x (a s) ∂haarProb F.G < ∫ y, pen x y ∂g.σ := by
    have e s : a s ≠ x := fun h => hx ⟨s,h⟩
    rw [pen_mean]
    simpa [pen, e] using g.song.pos x
  let := Fintype.ofFinite g.A
  intro x
  by_contra h
  apply lt_irrefl (1 : ℝ)
  nth_rw 1 [← total (haarProb F.G) a]
  conv_rhs => rw [← total g.σ id]
  exact Finset.sum_lt_sum
    (fun y _ => if h : y ∈ range a then (of_mem y h).le else (of_not y h).le)
    ⟨x, Finset.mem_univ _, of_not x h⟩

/-- Orbit size by comparing two laws for the diagonal response. -/
theorem crowd (bin : BinLaw) (b : AbsGal ℚ → g.A)
    (lc : IsLocallyConstant b) (cancel : ∀ t x y, b (t*x) = b (t*y) ↔ b x = b y)
    (art : ∀ (F : GField) p, p ∈ g.t.good → ∀ e,
      ∃ x, F.proj x = (g.B.artin F).h p e ∧ g.K (b 1) (b x) = g.response p e) :
    Surjective b := by
  obtain ⟨F,a,ab⟩ := factor b lc cancel
  suffices Surjective a by
    rw [← show a ∘ F.proj = b from funext ab]
    exact this.comp F.surjective_proj
  apply reaches g hp F
  · intro t x y
    obtain ⟨t,rfl⟩ := F.surjective_proj t
    obtain ⟨x,rfl⟩ := F.surjective_proj x
    obtain ⟨y,rfl⟩ := F.surjective_proj y
    simp only [← map_mul, ab]
    exact cancel _ _ _
  have lim := bin g.B F _ g.t.good_cofinite (fun s => pen (a 1) (a s))
  apply tendsto_nhds_unique (lim.mono_left g.song.large)
  obtain ⟨f,hf,test⟩ := nib g
  have pair :
      ∫ z, f (g.K z.1 z.2) ∂(g.σ.prod g.σ) = rk (g.song.x.atom (a 1)) := by
    rw [integral_prod _ Integrable.of_finite]
    have e (x) : ∫ y, f (g.K x y) ∂g.σ = rk (g.song.x.atom (a 1)) := by
      simp only [test, pen_mean]
      exact hp.uniform _ _
    simp [e]
  have iid := g.iid 0 1 zero_lt_one f hf
  rw [sub_zero, one_mul, integral_map (measurable_of_finite _).aemeasurable
    hf.aestronglyMeasurable, pair] at iid
  refine iid.congr fun n => Finset.sum_congr rfl fun p hp => ?_
  refine congrArg (weightP p * ·) (integral_congr_ae (Eventually.of_forall fun e => ?_))
  obtain ⟨x,frob,eq⟩ := art F p ((mem_primesIn ..).mp hp).1 e
  dsimp
  rw [← frob, ← eq, ab, ← map_one F.proj, ab, test]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

/-!
# Spinning the needle
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

open FundamentalCurve
open Table Finale Fwd Function Set _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology
open ArithmeticIntersections Pose
open scoped Ac InnerProductSpace

variable (g : Gig)

private theorem period_zero (p : g.t.good) {B C w r}
    (h : (g.tape w).Reads g.t.good p g.t.N B C r) (e : g.Eval p) :
    e.len (((g.tape w).lensPair g.B.P p r B C).cell {z | g.K z.1 z.2 ≠ 1}).obj = 0 := by
  have zero : (g.chord p g.t.N).cell {z | g.K z.1 z.2 ≠ 1} = ⊥ := by
    apply bot_unique
    apply g.chord_le
    intro a b ne _ _
    apply le_of_eq
    by_contra loud
    apply ne
    apply g.gram.one_iff.mpr
    refine (g.play p 0 _ _ ?_).2 rfl
    rw [g.chord_atom] at loud ⊢
    have e := g.D.periodic p 0 (g.song.x.atom b)
    rw [zero_add] at e
    rwa [e] at loud
  have bs : B.mass < w := h.src
  apply g.wet_zero p (B := g.frame B) (w := w) e h.pos.le
  erw [g.lens p h, g.stereo_cell p bs, zero, g.wet_bot]
  exact bot_le

private theorem concert [ETape.SlotRichAPI] (h : g.Tuned) :
    ∃ c : Pulse g.B.P g.A g.gram.V g.t.L,
      c.U = g.t.good ∧ c.u = g.gram.u ∧ c.ρ = g.response ∧ c.Valid ∧
      (∀ p e j, c.Bound p e j (g.notes p j)) ∧
      ∀ p e, c.Bound p e g.t.N {1} := by
  obtain ⟨hz,q,eq,v,cost⟩ := h
  let c : Pulse g.B.P g.A g.gram.V g.t.L :=
    ⟨g.t.good, g.gram.u, fun n => g.tape (n+1), g.σ, q, g.response⟩
  have vc : c.Valid :=
    { g.tower with
      cofinite := g.t.good_cofinite
      horizon := hz
      continuous := continuous_of_discreteTopology
      injective := g.gram.injective
      norm := g.gram.unit
      span := g.gram.span
      support := g.σ_support
      probe := v
      cheap := cost
      meas := fun _ hp => g.response_meas ⟨_,hp⟩
      plus := fun p e _ _ _ _ h => g.plus_zero ⟨p,h.mem⟩ h e
      minus := by
        intro p e d B C r h
        rw [show (starRingEnd ℂ) (c.ρ p e) = c.ρ p e from g.response_real ⟨p,h.mem⟩ e]
        exact g.minus_zero ⟨p,h.mem⟩ h e
      iid := by
        intro a b hab f hf _
        let : IsProbabilityMeasure c.σ := (g.tower.valid 0).prob
        rw [show c.q.innerU = g.song.probe from eq, c.law_eq_map continuous_of_discreteTopology]
        exact g.iid a b hab f hf }
  exact ⟨c,rfl,rfl,rfl,vc,fun p e _ _ _ _ _ h => g.note_zero ⟨p,h.mem⟩ h e,
    fun p e _ _ _ _ h => period_zero g ⟨p,h.mem⟩ h e⟩

variable (T : Tower g.B)

private structure Spun (a : TimeGroup T.K → g.A) : Prop where
  lc : IsLocallyConstant a
  isom (z x y) : g.K (a (z*x)) (a (z*y)) = g.K (a x) (a y)
  tangent (p) : p ∈ g.t.good → ∀ e z, Tangent T p e z →
    ∀ n : ℤ, z.1.toAdd = n * logPrime p →
    g.song.k (a 1) (a z) = g.c p n ∧
    (n = 0 ∨ n = g.t.N → a z = a 1) ∧
    (n = 1 → g.K (a 1) (a z) = g.response p e)

private theorem spun [T.Valid] [ETape.SlotRichAPI] (pose : Result) (h : g.Tuned) :
    ∃ a, Spun g T a := by
  obtain ⟨c, good, u, resp, vc, bd, period⟩ := concert g h
  obtain ⟨γ, o, cont, mem, tangent⟩ := pose T c vc
  rw [u] at mem
  choose a ha using (fun z => mem z o)
  have one : a 1 = o := g.gram.injective (by simp [ha])
  have hc : Continuous (g.gram.u ∘ a) := by
    simpa [Function.comp_def, ha] using cont (g.gram.u o)
  have hc' : Continuous a :=
    ((continuous_of_discreteTopology.isClosedEmbedding g.gram.injective).isEmbedding
      |>.continuous_iff).mpr hc
  refine ⟨a, (IsLocallyConstant.iff_continuous _).mpr hc', ?_, ?_⟩
  · intro z x y
    simp only [Gig.K, ha, map_mul]
    exact LinearIsometryEquiv.inner_map_map (γ z) (γ x (g.gram.u o)) (γ y (g.gram.u o))
  · intro p hp e z hz n t
    rw [one]
    have post := tangent p (by rwa [good]) e z hz n t
    rw [u, ← ha] at post
    have note := g.notes_decode (post _ (g.notes_closed p n) (bd _ _ _))
    refine ⟨note.1, ?_, ?_⟩
    · rintro (h|rfl)
      · exact note.2 h
      · exact (g.gram.one_iff.mp (post {1} isClosed_singleton (period p e))).symm
    · rintro rfl
      rw [← resp]
      exact post _ isClosed_singleton (vc.plus p e)

/-- Surjection from evaluation stabilizers to Artin readings (existential version). -/
def ArtLift : Prop :=
  ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid] (F : GField) p (e : (B.prime p).Eval),
    ∃ z, Tangent T p e z ∧ z.1.toAdd = logPrime p ∧
      F.proj (TimeGroup.gal T.K z) = (B.artin F).h p e

private theorem fills [T.Valid] [ComponentArtin T.K] [Stabilizers T.K]
    [StabProjection T.K]
    (bin : BinLaw) (art : ArtLift) (stab : Stabilized T)
    (hp : Perfect g.song) {a} (ha : Spun g T a) :
    ∃ b, Fills g.song b := by
  obtain ⟨b, hb, ba⟩ := locallyConstant_descend ha.lc
  have one : b 1 = a 1 := by simpa using ba 1
  have isom (z x y) : g.K (b (z*x)) (b (z*y)) = g.K (b x) (b y) := by
    obtain ⟨z,rfl⟩ := TimeGroup.gal_surjective T.K z
    obtain ⟨x,rfl⟩ := TimeGroup.gal_surjective T.K x
    obtain ⟨y,rfl⟩ := TimeGroup.gal_surjective T.K y
    rw [← map_mul, ← map_mul, ba, ba, ba, ba, ha.isom]
  refine ⟨b, crowd g hp bin b hb ?_ ?_, hb, ?_, ?_⟩
  · intro z x y
    have q (x y) : g.K x y = 1 ↔ x = y := g.gram.one_iff
    rw [← q, isom, q]
  · intro F p h e
    obtain ⟨z,hz,t,eq⟩ := art T F p e
    refine ⟨_,eq,?_⟩
    rw [one,ba]
    exact (ha.tangent p h e z hz 1 (by simp [t])).2.2 rfl
  · intro x y
    apply g.gram.decode g.diag_eq
    change g.K _ _ = g.K _ _
    simpa using isom x x⁻¹ y
  · intro v hv σ n hn u
    obtain ⟨x,z,hx,hz,gal,t⟩ := tangent_conj (K := T.K) v σ n hn u
    obtain ⟨e,he⟩ := stab.of_point v x hx
    have post := ha.tangent v.p hv e z (he z hz) n t
    rw [← gal, ba, one]
    exact ⟨post.1,post.2.1⟩

theorem spinning [PNT.FrobeniusDensity] [HaveTower] [HaveComponent]
    [HaveStabilizers] [ETape.SlotRichAPI] [ConcertAPI] [PNT.PrimeTheorem]
    (pose : Result) (bin : BinLaw) (art : ArtLift)
    (stab : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], Stabilized T) :
    Spin := by
  intro R _ _ t r c W th song hp
  obtain ⟨L,len,th⟩ := th
  obtain ⟨B,T,s,b,tv,one,laws,pins⟩ := th song.D
  let g : Gig := { R, r, t, c, W, L, len, song, B, T, s, tv, one, laws, pins }
  obtain ⟨U,hU⟩ := HaveTower.valid g.B
  have := HaveComponent.component U
  obtain ⟨a,ha⟩ := spun g U pose g.tuned
  obtain ⟨b,hb⟩ := fills g U bin art (stab U) hp ha
  exact of_fills _ hb hp.inj

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
