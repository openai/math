module

public import OAI.NumberTheory.Langlands.LocalAssembly.Concrete

/-!
# Archimedean coordinates on pin kernels

At high stages the finite projection accounts for the entire Galois
group. The coordinate on the kernel is the relative ψ transported to
the chosen complex plane.
-/

public section
noncomputable section

open Function Topology

namespace OAI.NumberTheory.Langlands.LocalAssembly.Arch

open Langlands

open Langlands.AbsGal Langlands.WeilAtlas Langlands.CFT

@[expose] def High (L : LObj) : Prop := ∀ σ : AbsGal L, σ = 1

open Filter in
theorem eventually_high [CFT.LocalFormation] {K : LObj} [IsArch K] (T : Atlas P K) :
    ∀ᶠ n in atTop, High (T.L n) := by
  have := finite_arch K
  obtain ⟨n, hn⟩ := T.basis.mem_iff.mp (show {(1 : AbsGal K)} ∈ 𝓝 1 by simp [nhds_discrete])
  refine (eventually_ge_atTop n).mono fun m hm σ =>
    (T.f m).injective_galMap (T.f m).fin ?_
  rw [map_one]
  exact hn (T.basis.antitone hm (show (T.f m).galMap σ ∈ (T.f m).range from ⟨_, rfl⟩))

variable {K L : LObj}

theorem High.range (h : High L) (f : Arrow K L) {σ} (hσ : σ ∈ f.range) : σ = 1 := by
  obtain ⟨τ, rfl⟩ := hσ
  rw [h τ, map_one]

theorem High.inj (h : High L) (f : GArrow K L) : Injective f.q :=
  (injective_iff_map_eq_one f.q).mpr fun σ hσ => h.range f.toArrow ((f.one_iff σ).mp hσ)

variable [IsArch K] (f : GArrow K L)

def e : L →+* ℂ :=
  (archAlgEquiv K).toRingHom.comp (f.emb f.fin)

theorem e_base (x) : e f (f.base x) = archEmb K x := by
  change archAlgEquiv K _ = _
  rw [f.emb_base, archAlgEquiv_algebraMap]

theorem twist_e [IsArch L] (x) : f.archTwist (e f x) = archEmb L x := by
  change f.archTwist (archAlgEquiv K _) = _
  rw [f.archTwist_archAlgEquiv, f.bar_emb, archAlgEquiv_algebraMap]

theorem e_isometry : Isometry (e f) := by
  have := (f.base.isArch_iff f.good).mp ‹IsArch K›
  intro x y
  rw [← (f.isometry_archTwist f.good).edist_eq, twist_e, twist_e]
  exact isometry_archEmb _ _ _

theorem High.e_surj (h : High L) : Surjective (e f) := by
  have := (f.base.isArch_iff f.good).mp ‹IsArch K›
  rcases absDegree_arch L with h' | h'
  · exact (archConj_ne_one h' (h _)).elim
  intro z
  obtain ⟨x, hx⟩ := surjective_archEmb h' (f.archTwist z)
  exact ⟨x, f.archTwist.injective ((twist_e f x).trans hx)⟩

theorem e_act (hr : absDegree K = 1) (x : L) :
    e f (f.q (archConj K) x) = starRingEnd ℂ (e f x) := by
  change archAlgEquiv K _ = _
  rw [GArrow.q, f.emb_res, archAlgEquiv_archConj hr]
  rfl

theorem e_comp {M : LObj} [IsArch M] (a : Arrow K M) (b : GArrow M L)
    (d : Cut f a b) (x) :
    e b x = a.archTwist (e f x) := by
  have := (f.base.isArch_iff f.good).mp ‹IsArch K›
  have he : f.archTwist = b.archTwist.comp a.archTwist := by
    have hc := congrArg Arrow.toClosureHom d.eq
    rw [← hc]; exact a.comp_archTwist b.toClosureHom
  apply b.archTwist.injective
  rw [twist_e, ← RingHom.comp_apply, ← he, twist_e]

private theorem pair [Fintype f.base.Gal] (h : High L) (hr : absDegree K = 1)
    [DecidableEq f.base.Gal] :
    1 ≠ f.q (archConj K) ∧ (Finset.univ : Finset f.base.Gal) = {1, f.q (archConj K)} := by
  refine ⟨fun hn => archConj_ne_one hr (h.inj f (by rw [map_one]; exact hn.symm)), ?_⟩
  ext x
  obtain ⟨σ, rfl⟩ := f.onto x
  rcases eq_one_or_archConj σ with rfl | rfl <;> simp

variable [CFT.LocalFormation] {B : LObj} {T : Atlas P B} {a : Arrow B K}
  {D : Type} [Group D] [TopologicalSpace D]
  (p : Pin T a D) {n : ℕ} (b : GArrow K (T.L n))

@[expose] def coord (x : D) : ℂ :=
  e b ((T.rel n).ψ (p.incl x))

variable (d : Cut (T.f n) a b)

omit [IsArch K] in
private theorem kernel {x} (h : p.gal x = 1) : p.proj b x = 1 := by
  change b.q (p.gal x) = _
  rw [h, map_one]

private theorem cover {x} (h : p.gal x = 1) :
    coord p b x = e b ((p.chart d).ψ x) :=
  congrArg (fun y : (T.L n : Type)ˣ => e b y) ((p.pulls d).psi x (kernel p b h)).symm

private theorem trace (x) : archEmb K (p.cl x) = e b ((p.chart d).trace x) := by
  rw [← p.map_cl d]
  exact (e_base b _).symm

include d

theorem complex (hc : absDegree K = 2) (x) : archEmb K (p.cl x) = coord p b x := by
  let : Unique b.base.Gal :=
    ⟨⟨1⟩, fun σ => by obtain ⟨τ, rfl⟩ := b.onto σ; rw [eq_one_of_complex hc τ, map_one]; rfl⟩
  have h := eq_one_of_complex hc (p.gal x)
  rw [trace p b d, cover p b d h, (p.chart d).trace_ker _ (kernel p b h), Fintype.prod_unique,
    show (default : b.base.Gal) = 1 from rfl, act_one]

omit d in
private theorem conj_val (hr : absDegree K = 1) (z) :
    e b (P.ρ b (b.q (archConj K)) z) = starRingEnd ℂ (e b z) := by
  rw [P.act]
  exact e_act b hr _

variable (hi : High (T.L n)) (hr : absDegree K = 1)
include hr

theorem conj (x) (hx : p.gal x = archConj K) (y) (hy : p.gal y = 1) :
    coord p b (x * y / x) = starRingEnd ℂ (coord p b y) := by
  have hx' : p.proj b x = b.q (archConj K) := congrArg _ hx
  rw [cover p b d (by rw [map_div, map_mul, hy, mul_one, div_self']),
    cover p b d hy, (p.chart d).conj _ (kernel p b hy), hx', conj_val b hr]

include hi

theorem positive (x) (h : p.gal x = 1) :
    archEmb K (p.cl x) = Complex.normSq (coord p b x) := by
  classical
  have := b.fin.gal
  let := Fintype.ofFinite b.base.Gal
  obtain ⟨hne, u⟩ := pair b hi hr
  rw [trace p b d, cover p b d h, (p.chart d).trace_ker _ (kernel p b h), u,
    Finset.prod_pair hne, act_one, Units.val_mul, map_mul, conj_val b hr, Complex.mul_conj]

theorem negative (x) (h : p.gal x = archConj K) :
    archEmb K (p.cl x) = coord p b (x ^ 2) := by
  classical
  have := b.fin.gal
  let := Fintype.ofFinite b.base.Gal
  obtain ⟨hne, u⟩ := pair b hi hr
  have gen : Generates (p.proj b x) := by
    intro σ
    obtain ⟨τ, rfl⟩ := b.onto σ
    rcases eq_one_or_archConj τ with rfl | rfl
    · exact ⟨0, by rw [pow_zero, map_one]⟩
    · exact ⟨1, by rw [pow_one]; exact congrArg b.q h⟩
  have card : Nat.card b.base.Gal = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card, u, Finset.card_pair hne]
  have sq : p.gal (x ^ 2) = 1 := by rw [map_pow, sq, mul_eq_one_iff_inv_eq, arch_inv]
  rw [trace p b d, cover p b d sq, (p.chart d).trace_generator x gen, card]

end OAI.NumberTheory.Langlands.LocalAssembly.Arch
