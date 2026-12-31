module

public import OAI.NumberTheory.Langlands.Reel.Green
public import OAI.NumberTheory.Langlands.Reel.Encoder.Certified
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.Draws.IntegralRestriction
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Certified encoders for recorded colors

We return a filter to handle merging encoder requests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands RepresentationTheory.Langlands
open _root_.Filter
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {C : Reel K}
    {D : Hub} {I : Type} [Fintype I] [DecidableEq I]


abbrev encode (M : Band D I) (k) := M.map (Word.mk k)

def Recorded (C : Reel K) (M : Band D I) : Prop :=
  ∀ k g h, (C.F k).proj g = (C.F k).proj h → encode M k g = encode M k h

/-- An encoder receives a particular band. -/
def Encoder.Receives (S : C.Encoder D.ℓ) (M : Band D I) : Prop :=
  ∀ k, ∃ L : Matrix (Fin S.n) (Fin S.n) (ZMod (D.ℓ.val ^ k)) →+ Matrix I I (D.W k),
    ∀ g, encode M k g = L (S.ρ k ((C.F k).proj g))

variable {S : C.Encoder D.ℓ} {M : Band D I}


lemma Encoder.Receives.realizes (h : S.Receives M)
    {k} {A : Type*} [AddCommMonoid A] {f : C.A k → A}
    (T : Matrix I I (D.W k) →+ A)
    (e : ∀ g, f ((C.F k).proj g) = T (encode M k g)) :
    S.Realizes k f := by
  obtain ⟨L,r⟩ := h k
  refine ⟨T.comp L,fun x => ?_⟩
  obtain ⟨g,rfl⟩ := (C.F k).surjective_proj x
  rw [e,r]
  rfl

def submat {I J R : Type} [AddCommMonoid R] (i : I → J) :
    Matrix J J R →+ Matrix I I R :=
  ⟨⟨fun m => m.submatrix i i,rfl⟩,fun _ _ => rfl⟩

variable {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {P : ∀ i, Band D (J i)}

lemma Recorded.pi (h : ∀ i, Recorded C (P i)) :
    Recorded C (MatRep.pi P) := by
  intro k g g' e
  rw [encode,MatRep.map_pi,MatRep.pi_eq_iff]
  exact fun i => h i k g g' e

lemma Encoder.Receives.pi (h : S.Receives (MatRep.pi P)) (i) : S.Receives (P i) := by
  intro k
  obtain ⟨L,r⟩ := h k
  refine ⟨(submat (Sigma.mk i)).comp L,fun g => ?_⟩
  rw [AddMonoidHom.comp_apply,← r,encode,encode,MatRep.map_pi]
  exact (MatRep.pi_sub (fun i => encode (P i) k) g i).symm

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : QpBar ℓ ≃+* ℂ} {j : Port D ι}

structure Air (C : Reel K) (j : Port D ι) where
  waves : Filter (C.Encoder D.ℓ)
  [nb : waves.NeBot]
  cert : ∀ᶠ S in waves, S.Certified
  play {I : Type} [Fintype I] [DecidableEq I] {M : Band D I} :
    Green j M → Recorded C M → ∀ᶠ S in waves, S.Receives M

attribute [instance] Air.nb

variable [GeoAPI]

omit [PeriodRings] [GeoAPI] in
private lemma push {A B L : Type} [Monoid A] [Monoid B] [Monoid L]
    (p : A →* B) (s : Function.Surjective p)
    (m : A →* L) (h : ∀ x y, p x = p y → m x = m y) :
    ∃ r : B →* L, ∀ x, r (p x) = m x := by
  choose t e using s
  refine ⟨⟨⟨fun b => m (t b),?_⟩,?_⟩,fun _ => h _ _ (e _)⟩
  · exact (h (t 1) 1 (by rw [e,map_one])).trans (map_one _)
  · exact fun x y => (h (t (x*y)) (t x*t y) (by rw [map_mul,e,e,e])).trans (map_mul ..)

lemma Green.draw (h : Green j M) (r : Recorded C M) :
    ∃ S : C.Encoder D.ℓ, S.Certified ∧ S.Receives M := by
  obtain rfl := j.res
  let := resAlgebra D.K
  have := LocalFld.finiteDimensional ℚ_[D.ℓ.val] D.K
  obtain ⟨n,N,d⟩ := ZpMatRep.Draws.exists_rep (p := D.ℓ.val) M
  have g : green N.barRep := by
    refine green.iso (green.pi fun σ => ?_) d.barRep.symm
    exact h.any σ.toRingHom (isometry_of_isAlgebraic σ)
  have stage k : ∃ R : C.A k →* Matrix (Fin n) (Fin n) (ZMod (D.ℓ.val ^ k)),
      ∀ x, R ((C.F k).proj x) = N.red k x := by
    obtain ⟨L,e⟩ := d.forward_mod k
    exact push (C.F k).proj (C.F k).surjective_proj _ (fun x y p =>
      (e x).symm.trans ((congrArg L (r k x y p)).trans (e y)))
  choose R e using stage
  refine ⟨⟨n,R⟩,⟨N,g.1,g.2,e⟩,fun k => ?_⟩
  obtain ⟨L,b⟩ := d.backward_mod k
  refine ⟨L,fun x => ?_⟩
  change _ = L (R k _)
  rw [e,b]
  rfl

structure Request (C : Reel K) (j : Port D ι) where
  ix : Type
  [fi : Fintype ix]
  [de : DecidableEq ix]
  band : Band D ix
  green : Green j band
  recd : Recorded C band

attribute [instance] Request.fi Request.de

lemma play_finite (p : I → Request C j) :
    ∃ S : C.Encoder D.ℓ, S.Certified ∧ ∀ i, S.Receives (p i).band := by
  obtain ⟨S,c,h⟩ := (Green.pi (fun i => (p i).green)).draw
    (Recorded.pi fun i => (p i).recd)
  exact ⟨S,c,h.pi⟩

theorem air (C : Reel K) (j : Port D ι) : Nonempty (Air C j) := by
  classical
  have step (s : Finset (Request C j)) :
      ∃ S : C.Encoder D.ℓ, S.Certified ∧ ∀ p ∈ s, S.Receives p.band := by
    let e := Fintype.equivFin s
    obtain ⟨S,c,h⟩ := play_finite (fun i => (e.symm i).val)
    refine ⟨S,c,fun p hp => ?_⟩
    obtain ⟨i,z⟩ := e.symm.surjective ⟨p,hp⟩
    change S.Receives (Subtype.val (⟨p,hp⟩ : s)).band
    rw [← z]; exact h i
  choose S c h using step
  refine ⟨⟨atTop.map S,eventually_map.mpr (Eventually.of_forall c),?_⟩⟩
  intro I _ _ M g r
  let p : Request C j := ⟨I,M,g,r⟩
  refine eventually_map.mpr ?_
  filter_upwards [eventually_ge_atTop ({p} : Finset (Request C j))] with s hs
  exact h s p (hs (by simp))

end OAI.NumberTheory.Langlands.Reel
