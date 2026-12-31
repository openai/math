module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Reed
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vox.Fibre
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.Order
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Amplifying panels to finite free algebras

Take a Vox in R. Amplify by testing it on each coordinate.
By the universal property it's the greatest Vox on S which,
on any column of the basis, stays below the original Vox.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vox

open EN MT AddGroup Module

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type} (b : Basis ι R S)

/-- Column along x. -/
def rail (R : Type) [CommRing R] {S : Type} [CommRing S] [Algebra R S] (x : S) :
    R →+ S where
  toFun r := r • x
  map_zero' := zero_smul ..
  map_add' r t := add_smul r t x

lemma rail_apply (x : S) (r : R) : rail R x r = r • x := rfl

def dial (i : ι) : S →+ R := (b.coord i).toAddMonoidHom

lemma dial_apply (i) (x) : dial b i x = b.repr x i := rfl

lemma dial_rail (x : S) (i) :
    (dial b i).comp (rail R x) = .mulLeft (dial b i x) := by
  ext r
  exact (map_smul (b.coord i) r x).trans (mul_comm ..)

lemma channel (i) : (dial b i).comp (rail R (b i)) = .id _ := by
  ext r
  rw [dial_rail]
  simp [dial_apply]

lemma quiet {i j} (ne : i ≠ j) : (dial b i).comp (rail R (b j)) = 0 := by
  rw [dial_rail]
  ext r
  simp [dial_apply, ne.symm]

variable [Fintype ι]

lemma rebuild (x : S) : ∑ i, rail R (b i) (dial b i x) = x :=
  b.sum_repr x

section Mono

variable {G : Geo finiteKit} {P : Vox G R}

/-- Amplify. -/
def amp (P : Vox G R) : Vox G S :=
  Finset.univ.sup fun i => P.pull (dial b i)

lemma dial_le_amp (P : Vox G R) (i) : P.pull (dial b i) ≤ P.amp b :=
  Finset.le_sup (f := fun i => P.pull (dial b i)) (Finset.mem_univ i)

lemma amp_mono : Monotone (amp (G := G) b) :=
  fun _ _ h => Finset.sup_mono_fun fun _ _ => pull_mono _ h

lemma amp_sup (P Q : Vox G R) : (P ⊔ Q).amp b = P.amp b ⊔ Q.amp b :=
  le_antisymm
    (Finset.sup_le fun i _ => sup_le_sup (dial_le_amp b P i) (dial_le_amp b Q i))
    (sup_le (amp_mono b le_sup_left) (amp_mono b le_sup_right))

lemma Stable.rail_le (h : P.Stable) (x : S) : (P.amp b).pull (rail R x) ≤ P := by
  unfold amp
  rw [pull_finset_sup]
  apply Finset.sup_le; intro i _
  rw [← pull_comp, dial_rail]
  exact h _

lemma amp_base (P : Vox G R) (r : R) :
    algebraMap R S r • P.amp b = (r • P).amp b := by
  unfold amp
  rw [act_finset_sup]
  apply Finset.sup_congr rfl; intro i _
  rw [acts, acts, ← pull_comp, ← pull_comp]
  congr 1
  ext x
  change b.coord i (algebraMap R S r * x) = r • b.coord i x
  rw [← Algebra.smul_def, map_smul]

variable [Echo.Caliper G]

lemma le_amp {Q : Vox G S} (h : ∀ i, Q.pull (rail R (b i)) ≤ P) : Q ≤ P.amp b := by
  intro _ _ _ j
  have e : ∑ i, (rail R (b i)).comp ((dial b i).comp j) = j := by
    ext a; simp [rebuild]
  refine (congrArg Q.run e).ge.trans ((Q.run_sum ..).trans (Finset.sup_le fun i _ => ?_))
  exact (h i ((dial b i).comp j)).trans (dial_le_amp b P i j)

lemma Stable.amp (h : P.Stable) : (P.amp b).Stable := by
  intro y
  apply le_amp
  intro i
  rw [acts, ← pull_comp]
  have e : (AddMonoidHom.mulLeft y).comp (rail R (b i)) = rail R (y*b i) := by
    ext r; exact mul_smul_comm ..
  rw [e]
  exact h.rail_le ..

lemma drop_finset_sup {α : Type*} (s : Finset α) (Q : α → Vox G R) {t : ℝ}
    (ht : 0 ≤ t) : (s.sup Q).drop t = s.sup fun i => (Q i).drop t := by
  apply ext; intro _ _ _ j
  classical
  induction s using Finset.induction_on with
  | empty => simp [run_drop _ _ ht, Echo.bot_drop ht]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, run_sup, ← ih,
      run_drop _ _ ht, run_drop _ _ ht, run_drop _ _ ht, run_sup]
    exact Echo.sup_drop _ _ ht

lemma drop_amp (P : Vox G R) {t : ℝ} (ht : 0 ≤ t) :
    (P.amp b).drop t = (P.drop t).amp b :=
  drop_finset_sup _ _ ht

end Mono

variable {A : Type} [AddCommGroup A]

/-- Direct sum probe. -/
def rails (j : A →+ R) : (ι → A) →+ S where
  toFun v := ∑ i, rail R (b i) (j (v i))
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

lemma dial_rails (j : A →+ R) (i) (v) : dial b i (rails b j v) = j (v i) := by
  unfold rails
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum, Finset.sum_eq_single i]
  · exact DFunLike.congr_fun (channel b i) _
  · intro _ _ ne; exact DFunLike.congr_fun (quiet b ne.symm) _
  · simp

variable [FG A]

section Mass

variable {G : Geo finiteKit} [Echo.Caliper G]

lemma size_rails (P : Vox G R) (j : A →+ R) :
    (P.amp b).size (rails b j) = Fintype.card ι * P.size j := by
  unfold size amp
  rw [run_finset_sup]
  classical
  have e (i) : (dial b i).comp (rails b j) = j.comp (Pi.evalAddMonoidHom _ i) := by
    ext v; exact dial_rails ..
  simp_rw [run_pull,e,P.comp]
  rw [Echo.len_finset_sup_pull (fun _ => P.run j) _ (AddMonoidHom.single _)]
  · simp
  · intro i; ext; simp
  · intro i j ne; ext; simp [ne]

lemma size_finset_sup {α : Type*} (s : Finset α) (p : α → Vox G R) (j : A →+ R) :
    (s.sup p).size j ≤ ∑ i ∈ s, (p i).size j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size, Echo.len_bot]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (Echo.len_sup_le ..).trans (add_le_add le_rfl ih)

lemma Scale.amp {P : Vox G R} {d : ℝ} (h : P.Scale d) :
    (P.amp b).Scale (Fintype.card ι * d) where
  bound := by
    intro _ _ _ i
    refine (size_finset_sup _ _ _).trans
      ((Finset.sum_le_sum (g := fun _ => d)
        fun k _ => h.bound ((dial b k).comp i)).trans_eq ?_)
    simp
  attain := by
    obtain ⟨_,_,_,j,hj⟩ := h.attain
    exact ⟨_,_,inferInstance,rails b j, by rw [size_rails,hj]⟩

lemma Seen.amp {P : Vox G R} {j : A →+ R} (h : P.Seen j) :
    (P.amp b).Seen (rails b j) :=
  let s : P.Scale (P.size j) := ⟨h, _, _, inferInstance, j, rfl⟩
  (s.amp b).seen (size_rails ..).ge

lemma Seen.of_factor {P : Vox G R} {D : Type} [AddCommGroup D] [FG D]
    {j : A →+ R} {i : D →+ R} (h : P.Seen j)
    (f : A →+ D) (e : i.comp f = j) : P.Seen i := by
  subst j
  apply h.of_full
  unfold size; rw [P.comp]; exact Echo.len_pull_le ..

end Mass

variable {B : Bank} [Echo.Console B]
open scoped Echo.Console
open Analysis.Langlands.Square MT.Model

lemma lit_finset_sup {α : Type*} (s : Finset α) (p : α → Vox B.geo R)
    {c} {t : ℝ} (hc : MeasurableSet c) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, Lit B (p i) c t) : Lit B (s.sup p) c t := by
  intro _ _ _ j
  refine ⟨hc,ht,fun f => ?_⟩
  rw [run_finset_sup]
  exact Finset.sup_le fun i hi => (h i hi j).le_lamp
    (f.down ((Finset.le_sup (f := p) hi) j))

lemma Lit.amp {P : Vox B.geo R} {s t} (l : Lit B P s t) :
    Lit B (P.amp b) s t :=
  lit_finset_sup _ _ (l (0 : ℤ →+ R)).meas (l (0 : ℤ →+ R)).nonneg
    (fun i _ _ _ _ j => l ((dial b i).comp j))

lemma hears_rail {m : Model B} {P : Vox B.geo R} {u}
    (h : m.Hears P u) (st : P.Stable) (x : S) :
    m.Hears (P.amp b) (rail R x ∘ u) :=
  (hears_pull h.low _).mp (h.mono (st.rail_le b x))

lemma hears_dial {m : Model B} {P : Vox B.geo R} {u}
    (h : m.Hears (P.amp b) u) (i) : m.Hears P (dial b i ∘ u) :=
  (hears_pull h.low _).mp (h.mono (dial_le_amp b P i))

lemma hears_sum {m : Model B} {P : Vox B.geo R}
    {α : Type*} (s : Finset α) {u : α → Ω → R} (h : ∀ i ∈ s, m.Hears P (u i)) :
    m.Hears P (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; apply hears_zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

lemma Panel.amp {F : Image → Vox B.geo R} {d : ℝ} (p : Panel B F d) :
    Panel B (fun f => (F f).amp b) (Fintype.card ι * d) where
  stable hf := (p.stable hf).amp b
  mono hf hg le := amp_mono b (p.mono hf hg le)
  sup hf hg := by rw [p.sup hf hg, amp_sup]
  peel hf _ ht _ _ _ j := by dsimp only; rw [← run_drop _ _ ht, drop_amp _ _ ht, p.drop hf ht]
  lit hf hs ht le := (p.lit hf hs ht le).amp b
  scale hf := by rw [mul_assoc]; exact (p.scale hf).amp b
  charge := by
    intro f g h hf hg hh s t c m u v hu hv k l
    have e (u : Ω → S) : ∑ i, rail R (b i) ∘ dial b i ∘ u = u := by
      ext; simp [rebuild]
    rw [← e u, ← e v, Finset.sum_mul]
    apply hears_sum; intro i _
    rw [Finset.mul_sum]
    apply hears_sum; intro j _
    have z := p.charge hf hg hh c (hu.map (dial b i)) (hv.map (dial b j))
      (hears_dial b k i) (hears_dial b l j)
    convert hears_rail b z (p.stable hh) (b i * b j) using 1
    ext
    simp [rail_apply, Algebra.smul_def]
    ring

end OAI.NumberTheory.Langlands.WeightMonodromy.Vox

/-!
# Panels in A_inf tensor a number ring

Amplify a Reed along the integral basis.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open NumberField Module

namespace Reed

open Analysis.Langlands ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]
variable (K : Type) [Field K] [NumberField K]

local notation "A" => AinfC p
local notation "T" => AinfOrder p K

abbrev Seats := Fin (finrank ℚ K)

opaque chord : Basis (Seats K) ℤ (𝓞 K) :=
  Module.finBasisOfFinrankEq _ _ (RingOfIntegers.rank K)

opaque choirAux : {b : Basis (Seats K) A T //
    ∀ i, b i = algebraMap (𝓞 K) _ (chord K i)} :=
  ⟨((chord K).baseChange A).map
    (Algebra.IsPushout.equiv ℤ A (𝓞 K) T).toLinearEquiv, by
      simp [Algebra.IsPushout.equiv_tmul]⟩

/-- Basis for the amplified Reed. -/
def choir := (choirAux p K).1

lemma choir_apply (i) : choir p K i = algebraMap (𝓞 K) T (chord K i) :=
  (choirAux p K).2 i

/-- Integer probe. -/
def mic : 𝓞 K →+ T := (algebraMap (𝓞 K) T).toAddMonoidHom

open Vox

lemma rails_mic : (mic p K).comp (chord K).equivFun.symm.toLinearMap.toAddMonoidHom =
    rails (choir p K) (Int.castAddHom A) := by
  apply DFunLike.ext; intro z
  change mic p K ((chord K).equivFun.symm z) = ∑ i, (z i : A) • choir p K i
  simp [Basis.equivFun_symm_apply, choir_apply, mic, Algebra.smul_def]

open MT
open scoped Echo.Console

variable {p} {B : Bank} {mode : Mode} {O : Optic B p mode}

/-- Amplified panel windows. -/
def sea (R : Reed O) (n : ℕ) (f : Image) := (R.tone n f).amp (choir p K)

abbrev level (R : Reed O) (f : Image) := fun n => R.sea K n f

/-- Fibre of x on a narrow frame. -/
abbrev slot (R : Reed O) (f : Image) (x : T) := fibre (R.level K f) x

variable (R : Reed O) [Echo.Console B] {f : Image}

lemma wall (n) : Panel B (R.sea K n) (finrank ℚ K * (n : ℝ)) := by
  unfold sea
  simpa only [Seats, Fintype.card_fin] using (R.panel n).amp (choir p K)

lemma sea_seen (hf : Strip p f) (n) : (R.sea K n f).Seen (mic p K) :=
  ((R.seen n hf).amp (choir p K)).of_factor _ (rails_mic p K)

lemma sea_size (hf : Strip p f) (n) :
    (R.sea K n f).size (mic p K) =
      finrank ℚ K * (n : ℝ) * ∫ x, f x ∂Square.rays :=
  ((R.wall K n).scale hf.toFrame).size (R.sea_seen K hf n)

lemma well (hf : Strip p f) : Reservoir (mic p K) p (R.level K f) where
  stable n := (R.wall K n).stable hf.toFrame
  seen := R.sea_seen K hf
  size_add n m := by rw [R.sea_size K hf, R.sea_size K hf, R.sea_size K hf, Nat.cast_add]; ring
  shift n m := by
    dsimp only [level,sea]
    rw [← R.shift n m hf.toFrame, ← amp_base, map_pow, map_natCast]

omit [Echo.Console B] in
lemma sea_spend (hf : Frame f) (n) {r : ℚ} (hr : 0 < r) :
    algebraMap A T (boxBracket p r) • R.sea K n f = R.sea K n (MT.spend mode p r f) := by
  rw [sea, amp_base, R.spend n hf r hr]; rfl

omit [Echo.Console B] in
lemma dial_phi (p : ℕ) [Fact p.Prime] (j : ℤ) (i : Seats K) :
    (dial (choir p K) i).comp (AinfOrder.phi p K j).toAddMonoidHom =
    (boxPhi p j).toAddMonoidHom.comp (dial (choir p K) i) := by
  have e (k : Seats K) (x : AinfC p) :
      dial (choir p K) i (AinfOrder.phi p K j (x • choir p K k)) =
        boxPhi p j (dial (choir p K) i (x • choir p K k)) := by
    rw [Algebra.smul_def, map_mul, AinfOrder.phi_left,
      show AinfOrder.phi p K j (choir p K k) = choir p K k by simp [choir_apply],
      ← Algebra.smul_def, ← Algebra.smul_def]
    classical
    by_cases h : k = i <;> simp [dial_apply, h]
  apply DFunLike.ext; intro x
  change dial (choir p K) i (AinfOrder.phi p K j x) = boxPhi p j (dial _ _ _)
  rw [← (choir p K).sum_repr x]
  simp only [map_sum,e]

omit [Echo.Console B] in
lemma sea_slide (hf : Frame f) (n) (j : ℤ) :
    R.sea K n (MT.slide (j * Real.log p) f) =
    (R.sea K n f).pull (AinfOrder.phi p K j).toAddMonoidHom := by
  unfold sea amp
  rw [pull_finset_sup, R.slide n hf]
  simp_rw [← pull_comp, dial_phi]

/-- Comparison under coefficient maps. -/
lemma pipe {L : Type} [Field L] [NumberField L]
    (g : T →ₗ[A] AinfOrder p L) (hf : Frame f) (n) :
    (R.sea L n f).pull g.toAddMonoidHom ≤ R.sea K n f := by
  apply le_amp
  intro i
  have e : g.toAddMonoidHom.comp (rail A (choir p K i)) =
      rail A (g (choir p K i)) := DFunLike.ext _ _ fun x => g.map_smul x _
  rw [← pull_comp, e]
  exact ((R.panel n).stable hf).rail_le _ _

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy
