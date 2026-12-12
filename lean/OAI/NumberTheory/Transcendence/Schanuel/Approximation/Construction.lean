module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Packet
public import OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.Approximation
import OAI.NumberTheory.Transcendence.Schanuel.Approximation.Packets
import OAI.NumberTheory.Transcendence.Schanuel.Approximation.Coherence
import OAI.NumberTheory.Transcendence.Schanuel.Ax.Tangents
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! # Construction of arithmetic approximation data

Starting with a counterexample from the Ax step, use a sequence of
packets to construct coherent approximations. Verify the
transversality condition using derivations in an ultraproduct.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open ArithmeticPlane Places Orbit PolynomialGap

namespace Approximation

open MovingFlags Filter

variable {ι : Type} {K : IntermediateField ℚ ℂ}
variable {good : Law → Prop} {y z : Option ι → K} {i₀ : Option ι}

private def dlog (D : Derivation ℚ ℂ ℂ) : ℂ →+ ℂ where
  toFun x := D (Complex.exp x) / Complex.exp x
  map_zero' := by simp
  map_add' x y := by
    rw [Complex.exp_add, D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

private lemma on_plane {J : Finset ι} {η c : ℝ}
    (P : ScalePacket good y z i₀ J η c) (D : Derivation ℚ ℂ ℂ) (i) :
    let r := disc (P.sample ∘ y) (P.sample ∘ z) D
    r i = ∑ j, r (col J j) * ((P.W i j : ℂ)/P.p) := by
  have rel := congrArg D (P.rel i)
  have log := congrArg (dlog D) (P.linear P.center i)
  simp only [← nsmul_eq_mul, ← zsmul_eq_mul, map_sum, map_nsmul, map_zsmul] at rel log
  have h k : dlog D (P.L 1 k) = D (P.sample (y k)) / P.sample (y k) := by
    change D (Complex.exp _) / _ = _
    rw [P.exp P.center]; rfl
  simp only [h, nsmul_eq_mul, zsmul_eq_mul] at rel log
  simp only [disc_apply, Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div]

  have hp : (P.p : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  rw [eq_div_iff hp, mul_comm _ (P.p : ℂ), mul_sub, rel, log, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by rw [← mul_sub, mul_comm])

private abbrev U := hyperfilter ℕ

local instance : Module ℚ (UltraGerm U ℂ) := Algebra.toModule

private def tang (D : Derivation ℚ ℂ ℂ) : Derivation ℚ (UltraGerm U ℂ) (UltraGerm U ℂ) :=
  let f : UltraGerm U ℂ →+ UltraGerm U ℂ := {
    toFun := Germ.map D
    map_zero' := Germ.coe_eq.mpr (.of_forall (fun _ => map_zero D))
    map_add' x y := by
      induction x using Germ.inductionOn; induction y using Germ.inductionOn
      exact Germ.coe_eq.mpr (.of_forall (fun _ => map_add ..))
  }
  Derivation.mk' { f with map_smul' := map_rat_smul f } (by
    intro x y
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    rw [smul_eq_mul, smul_eq_mul]
    exact Germ.coe_eq.mpr (.of_forall (fun _ => D.leibniz ..)))

namespace PacketSequence

variable (C : PacketSequence good y z i₀)

private def samples (a : K) (n : ℕ) := (C.day n).sample a
private def dir (i) (j : Pivots C.J) (n) :=
  ((C.day n).W i j : ℂ) / (C.day n).p

private lemma span_all [Fintype ι]
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))
    (f : K →+* UltraGerm U ℂ)
    (hf : ∀ a ∈ Set.range y ∪ Set.range z, f a = seqGerm U (C.samples a)) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
      Submodule.span (UltraGerm U ℂ) (Set.range fun j i => seqGerm U (C.dir i j)) = ⊤ := by
  obtain ⟨D, hD⟩ : ∃ D : Derivation ℚ ℂ ℂ, D (y i₀) ≠ 0 := by
    by_contra! h
    exact ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr h)
  let t := tang D
  apply adv.ax f t
  · intro j i
    apply Germ.coe_eq.mpr
    refine .of_forall fun n => ?_
    change D (C.dir i j n) = 0
    simp [dir, Derivation.leibniz_div]
  · let r i n :=
      disc ((C.day n).sample ∘ y) ((C.day n).sample ∘ z) D i
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨fun j => seqGerm U (r (col C.J j)), ?_⟩
    funext i
    rw [Finset.sum_apply, disc_apply, Function.comp_apply, Function.comp_apply,
      hf _ (.inl ⟨i,rfl⟩), hf _ (.inr ⟨i,rfl⟩)]
    change ∑ j, Germ.coeRingHom U.toFilter
      (r (col C.J j) * C.dir i j) = seqGerm U (r i)
    rw [← map_sum]
    apply Germ.coe_eq.mpr
    refine .of_forall fun n => ?_
    rw [Finset.sum_apply]
    exact (on_plane (C.day n) D i).symm
  · refine ⟨i₀, ?_⟩
    rw [hf _ (.inl ⟨_,rfl⟩)]
    intro h
    have H : (fun n => D ((C.day n).sample (y i₀))) =ᶠ[U] (fun _ => 0) := Germ.coe_eq.mp h
    obtain ⟨n, hn⟩ := H.exists
    exact hD (by rwa [← (C.day n).moves])

private lemma k_grows : Tendsto (fun n => (C.day n).k) U atTop :=
  (tendsto_atTop_mono C.grows tendsto_id).mono_left Nat.hyperfilter_le_atTop

private def bundle : Bundle U where
  k := ⟨fun n => (C.day n).k, tendsto_natCast_atTop_atTop.comp C.k_grows⟩
  η := C.η
  pos := C.margin.1
  small := C.margin.2
  μ n := (C.day n).μ
  S n := {σ | ∃ u, σ ∈ (C.day n).event u}
  center n := ⟨0,(C.day n).center⟩
  mass n := ((C.day n).mass 0).trans ((C.day n).μ.mass_mono (fun _ h => ⟨0,h⟩))

private lemma save (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in U, ((C.day n).k : ℝ) ^ C.c n ≤ C.bundle.k.height n ^ r := by
  have := C.cheap.mono_left Nat.hyperfilter_le_atTop
  filter_upwards [this.eventually (ge_mem_nhds hr)] with n hn
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans (C.day n).large) hn

private lemma shadow (a : K) (ha : a ∈ Set.range y ∪ Set.range z) :
    C.bundle.Shadow (seqGerm U (C.samples a)) a :=
  C.bundle.shadow_of_close _ _
    ((C.bundle.light_fleck _).mpr (fun r hr => (C.save r hr).mono fun n hn =>
      ((C.day n).height a ha).trans hn))
    (1+2*C.bundle.η) (by linarith [C.bundle.pos])
    (.of_forall fun n _ ⟨_,h⟩ => (C.day n).close h a ha)

private theorem finish [Fintype ι] (adv : Counterexample y z K.val.toRingHom)
    (ht : Transcendental ℚ (y i₀ : ℂ)) :
    ∃ P : ApproxData (Pivots C.J) y z U, ∀ n, good (P.μ n) := by
  -- Embed K coherently
  obtain ⟨f, hf⟩ := C.bundle.extend K _ adv.generated (fun a ha => ⟨_, C.shadow a ha⟩)
  have lift_eq (a) (ha : a ∈ Set.range y ∪ Set.range z) :
      (f a : UltraGerm U ℂ) = seqGerm U (C.samples a) :=
    (hf a).unique (C.shadow a ha)
  have rep (a : K) : ∃ v, (f a : UltraGerm U ℂ) = seqGerm U v ∧
      (a ∈ Set.range y ∪ Set.range z → v = C.samples a) := by
    by_cases ha : a ∈ Set.range y ∪ Set.range z
    · exact ⟨_, lift_eq a ha, fun _ => rfl⟩
    · exact ⟨_, (Quotient.out_eq _).symm, fun h => (ha h).elim⟩
  choose eval lift eval_eq using rep
  have sh (a) : C.bundle.Shadow (seqGerm U (eval a)) a := by rw [← lift]; exact hf a

  -- The plane in the coherent field
  have ps (r : ℝ) (hr : 0 < r) := (C.save r hr).mono fun n hn => (C.day n).p_size.trans hn
  have ws (r : ℝ) (hr : 0 < r) := (C.save r hr).mono fun n hn i j =>
    ((C.day n).W_size i j).trans hn
  have pm : seqGerm U (fun n => ((C.day n).p : ℂ)) ∈ C.bundle.field := by
    simpa using C.bundle.integer_mem (fun n => (C.day n).p) (by simpa using ps)
  have qm (i j) : seqGerm U (C.dir i j) ∈ C.bundle.field :=
    div_mem (C.bundle.integer_mem _ (fun r hr => (ws r hr).mono fun _ h => h i j)) pm

  -- Assemble
  exact ⟨{
    adv := adv
    k := fun n => (C.day n).k
    k_large := fun n => (C.day n).large
    k_grows := C.k_grows
    η := C.η
    margin := C.margin
    d := fun n => (C.day n).d
    depth := fun n => (C.day n).depth
    p := fun n => (C.day n).p
    pos := fun n => (C.day n).pos
    W := fun n => (C.day n).W
    pivot := col C.J
    pivot_injective := Option.map_injective Subtype.val_injective
    pivot_none := ⟨none,rfl⟩
    diag := fun n => (C.day n).pivot
    offdiag := fun n => (C.day n).offdiag
    p_small := ps
    W_small := ws
    μ := fun n => (C.day n).μ
    packet := fun n => (C.day n).event
    mass := fun n u => le_trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast one_le_two.trans (C.day n).large)
      (show C.η-1 ≤ 2*C.η-1 by linarith [C.margin.1])) ((C.day n).mass u)
    center := fun n => (C.day n).center
    fixes := fun {n} => (C.day n).fixes
    eval := eval
    height := fun a =>
      (C.bundle.light_fleck _).mp ((C.bundle.mem_field _).mp (sh a).1).light
    close := fun a => (sh a).close.mono fun _ h _ σ hs => h σ ⟨_,hs⟩
    L := fun n => (C.day n).L
    period := fun {n} => (C.day n).period
    exp := fun {n _ _} h i => by rw [eval_eq _ (.inl ⟨i,rfl⟩)]; exact (C.day n).exp h i
    L_close := fun {n} => (C.day n).L_close
    linear := fun {n} => (C.day n).linear
    shoot := fun {n} => (C.day n).shoot
    M := C.bundle.field
    lift := f
    lift_eq := lift
    Q := Matrix.of (fun i j => ⟨_, qm i j⟩)
    Q_eq := fun _ _ => rfl
    p_mem := pm
    tame := fun a ha => by
      have h := ((C.bundle.mem_field _).mp ha).tame
      simpa only [one_mul] using! (C.bundle.cap.sub_seqGerm a).mp h 1 one_pos
    transverse := (Ax.disc_cover_map_iff _ _ _ C.bundle.field.subtype).mp
      (C.span_all adv ht (C.bundle.field.subtype.comp f) lift_eq)
  }, fun n => (C.day n).approved⟩

end PacketSequence
end Approximation

public theorem NoCounterexample.of_estimates :
    Sheets → SheetOrbits → PacketBound → NoApproxData → NoCounterexample := by
  rintro sheets stations service ⟨good, hg, no⟩ ι _ K y z adv
  obtain ⟨i, hi⟩ := adv.mov
  obtain ⟨C⟩ := Approximation.calendar hg adv i hi
  obtain ⟨P, hP⟩ := C.finish adv hi
  exact no ι _ K y z _ P hP

end OAI.NumberTheory.Transcendence.Schanuel
