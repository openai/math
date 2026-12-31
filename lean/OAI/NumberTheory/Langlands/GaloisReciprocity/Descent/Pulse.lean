module

public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.LocalMaps
public import OAI.NumberTheory.Langlands.Frob
public import OAI.NumberTheory.Langlands.Param.FiniteDefs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
public import OAI.NumberTheory.Langlands.GrunwaldAPI
public import OAI.NumberTheory.Langlands.FRep.OpenKer
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FiniteInd
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Pulse coding

Sending a row with a carrier means tensoring by some representation
and reading a trace on induction. We will use this to simultaneously
measure all the partial returns (individual traces when a power of
Frobenius causes a return to a block). Here we get a single Artin line
such that sending with it distinguishes **all possible rows** for
a given finite vocabulary, at each requested place and power.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open Extensions

/-!
## Return formula for induction

At a place unramified in the field extension and for the induction,
the trace of a Frobenius power on induction is
the sum of the partial returns, one per cycle (with the residue
degree as multiplicity). More precisely, the Frobenius cycles on the
embeddings correspond to places above one place; our formulas on both the
Galois and the parameter side are indexed directly by these places.

Here and in the decoding argument we only use geometric Frobenius.
-/

namespace Cycle

open GlobalLanglandsGroup LocalMaps

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Contributions of the individual cycles. -/
def row {f : E →+* F} {v : FinPlace E} (r : FinPlace F → Multiset ℂ)
    (n : ℕ) (w : FinFiber f v) : ℂ :=
  if w.val.inertiaDegOf f ∣ n then
    w.val.inertiaDegOf f * (r w.val).powerSum (n / w.val.inertiaDegOf f)
  else 0

variable {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

/-- Geometric Frobenius eigenvalues on the Galois side, viewed in ℂ. -/
def roots (X : FRep (QpBar p) (AbsGal F)) (w : FinPlace F) : Multiset ℂ :=
  (X.gFrobRoots w).map ι

theorem gal [IndFrobAPI]
    (X : FRep (QpBar p) (AbsGal F)) {f : ClosureHom E F} {v : FinPlace E}
    (hv : (X.galInd f).UnramifiedAt v) (n : ℕ) :
    (roots ι (X.galInd f) v).powerSum n =
      ∑ w : FinFiber f.base v, row (roots ι X) n w := by
  rw [roots, Multiset.powerSum_map, FRep.gFrobRoots, FRep.powerSum_roots,
    X.char_galInd_gFrob_pow hv, map_sum]
  symm
  apply Finset.sum_bij fun w _ => w.1
  · simp
  · exact fun _ _ _ _ => Subtype.ext
  · intro w hw
    rw [FinPlace.mem_over] at hw
    exact ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
  · intro w _
    rw [row]
    split
    · rw [roots, Multiset.powerSum_map, FRep.gFrobRoots, FRep.powerSum_roots,
        map_mul, map_natCast]
    · rw [map_zero]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F} {r : ClosureHom ℚ E}

open WeilDegree

private theorem param_aux
    (P : Param (ZF K e)) {w : FinPlace F} (hw : (P.locFin w).Unramified) (n : ℕ) :
    (P.gFrobRoots w).powerSum n =
      (P.locFin w).eulerPart.char ((frob _)⁻¹ ^ n) := by
  rw [P.gFrobRoots_eq, Param.powerSum_roots, hw.eulerPart_eq, ← hw.comp_inl,
    Param.char_comp (P.locFin w), map_pow]
  rfl

variable [LocMackey K]
  (a : MotionArc K r e) (P : Param (ZF K e)) {v : FinPlace E}

private theorem mackey (b : LocalMaps a.f.base) :
    (P.ind a.map).locFin v =
      ∑ w : FinFiber a.f.base v, (P.locFin w.1).ind (b.mapFin v w) :=
  congrArg (fun R => R.finite v) (P.locFamily_ind a b)

theorem unramified_of_ind
    (hv : ((P.ind a.map).locFin v).Unramified)
    (w : FinFiber a.f.base v) : (P.locFin w.1).Unramified := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  rw [mackey a P b, Param.unramified_sum] at hv
  specialize hv w (Finset.mem_univ _)
  by_cases hz : P.locFin w.1 = 0
  · simp [hz]
  exact ((Param.unramified_ind _ (b.good_weilFin v w)
    (LocalWeil.compatible_map _ _) hz).mp hv).1

theorem param
    (hv : ((P.ind a.map).locFin v).Unramified) (n : ℕ) :
    ((P.ind a.map).gFrobRoots v).powerSum n =
      ∑ w : FinFiber a.f.base v, row P.gFrobRoots n w := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  rw [param_aux _ hv, mackey a P b, Param.eulerPart_sum, Param.char_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc := LocalWeil.compatible_map (b.finite v w) (b.cont_fin v w)
  rw [Param.char_eulerPart_ind _ (b.good_weilFin v w) hc, row,
    param_aux _ (unramified_of_ind a P hv w)]
  have hd : hc.d = w.1.inertiaDegOf a.f.base := by
    rw [LocalWeil.compatible_map_d, resDegree, v.resCard_comp, w.1.resCard_comp,
      ← FinPlace.q_pow_inertiaDegOf w.2, Nat.log_pow v.one_lt_q]
  rw [hd]

end Cycle

/-!
## Tools for tagging

Polynomial encoding and realization of prescribed local tags by
an Artin line, using the prime exponent Grunwald theorem.
-/

namespace Tag

section

open _root_.Polynomial Filter

private theorem eventually_poly_eq (P Q : ℂ[X]) :
    ∀ᶠ q : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ q →
      P.eval ζ = Q.eval ζ → P = Q := by
  classical
  let roots := (P - Q).roots.toFinset
  have : ∀ᶠ q : ℕ in atTop, ∀ ζ ∈ (roots : Set ℂ), orderOf ζ < q :=
    (eventually_all_finite roots.finite_toSet).mpr fun _ _ => eventually_gt_atTop _
  filter_upwards [this] with q hq ζ hζ h
  by_contra ne
  have hmem : ζ ∈ roots :=
    Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr ne)).mpr (by
      rw [IsRoot, eval_sub, h, sub_self]))
  exact (hq ζ hmem).ne hζ.eq_orderOf.symm

private theorem choose_pair {S : Set ℂ[X]} (hS : S.Finite) :
    ∃ q : ℕ, q.Prime ∧ ∃ ζ : ℂ, ζ ^ q = 1 ∧
      ∃ rd : ℂ → ℂ[X], ∀ P ∈ S, rd (P.eval ζ) = P := by
  have : ∀ᶠ q : ℕ in atTop, ∀ P ∈ S, ∀ Q ∈ S,
      ∀ ζ : ℂ, IsPrimitiveRoot ζ q → P.eval ζ = Q.eval ζ → P = Q :=
    (eventually_all_finite hS).mpr fun _ _ =>
      (eventually_all_finite hS).mpr fun _ _ => eventually_poly_eq _ _
  obtain ⟨M, hM⟩ := eventually_atTop.1 this
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes M
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q := ⟨_, Complex.isPrimitiveRoot_exp q hp.ne_zero⟩
  have hi : Set.InjOn (Polynomial.eval ζ) S :=
    fun _ h _ h' => hM q hq _ h _ h' _ hζ
  exact ⟨q, hp, ζ, hζ.pow_eq_one, _, fun _ h => hi.leftInvOn_invFunOn h⟩

private theorem spacing (W : Type*) [Countable W] (N : ℕ) :
    ∃ k : W → ℕ, ∀ n ∈ Set.Ioc 0 N, ∀ m ∈ Set.Ioc 0 N, ∀ u v,
      n * k u = m * k v ↔ n = m ∧ u = v := by
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat W
  let k (u) := (N + 1) ^ i u
  have pos (u) : 0 < k u := pow_pos (Nat.succ_pos _) _
  have gap {n m u v} (hn : n ∈ Set.Ioc 0 N) (hm : m ∈ Set.Ioc 0 N)
      (h : i u < i v) : n * k u < m * k v :=
    calc
      _ < (N + 1) * k u :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hn.2) (pos u)
      _ ≤ k v := by
        unfold k
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (Nat.succ_pos _) h
      _ ≤ _ := Nat.le_mul_of_pos_left _ hm.1
  refine ⟨k, fun n hn m hm u v => ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩⟩
  rcases lt_trichotomy (i u) (i v) with h|h|h
  · exact ((gap hn hm h).ne e).elim
  · obtain rfl := hi h
    exact ⟨Nat.eq_of_mul_eq_mul_right (pos _) e, rfl⟩
  · exact ((gap hm hn h).ne e.symm).elim

end

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

private theorem character (w : FinPlace F) {q : ℕ} [NeZero q]
    (z : QpBar p) (hz : z ^ q = 1) :
    ∃ θ : AbsGal w.Comp →* QpBar p,
      IsOpen (θ.ker : Set (AbsGal w.Comp)) ∧ θ ^ q = 1 ∧
      (∀ g ∈ AbsGal.inertia _, θ g = 1) ∧ θ (AbsGal.gFrob _) = z := by
  let d (g : AbsGal w.Comp) := -ZHat.toZMod q (AbsGal.degree _ g).toAdd
  have hd : Continuous d :=
    ((ZHat.continuous_toZMod q).comp (AbsGal.degree w.Comp).continuous).neg
  let θ : AbsGal w.Comp →* QpBar p := {
    toFun := fun g => z ^ (d g).val
    map_one' := by simp [d]
    map_mul' := fun g h => by
      have add : d (g * h) = d g + d h := by simp [d, add_comm]
      rw [add, ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add] }
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_discrete {a : ZMod q | z ^ a.val = 1}).preimage hd
  · ext g
    change (z ^ (d g).val) ^ q = 1
    rw [pow_right_comm, hz, one_pow]
  · intro g hg
    have e : d g = 0 := by simp [d, (AbsGal.mem_inertia _ _).mp hg]
    change z ^ (d g).val = 1
    rw [e, ZMod.val_zero, pow_zero]
  · have e : d (AbsGal.gFrob _) = 1 := by simp [d]
    change z ^ (d (AbsGal.gFrob _)).val = z
    rw [e, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz, pow_one]

private theorem realize [GrunwaldAPI] (ι : QpBar p ≃+* ℂ) {q : ℕ} (hq : q.Prime)
    (z : FinPlace F → ℂ) (hz : ∀ w, z w ^ q = 1) {s : Set (FinPlace F)} (hs : s.Finite) :
    ∃ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 ∧ Y.OpenKer ∧
      ∀ w ∈ s, Y.UnramifiedAt w ∧ (Y.gFrobRoots w).map ι = {z w} := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hz' (w) : ι.symm (z w) ^ q = 1 := by rw [← map_pow, hz, map_one]
  choose θ ho hp hu he using fun w => character w _ (hz' w)
  let ψ : (v : Place F) → AbsGal v.Comp →* QpBar p
    | .finite w => θ w
    | .infinite _ => 1
  obtain ⟨χ, hoχ, -, hh⟩ := GrunwaldAPI.exists_char ⟨q, hq⟩ _
    (hs.image FinPlace.toPlace) ψ
    (by rintro _ ⟨w, _, rfl⟩; exact ho w)
    (by rintro _ ⟨w, _, rfl⟩; exact hp w)
  refine ⟨FRep.line χ, FRep.dim_line _, FRep.openKer_one.twist χ hoχ, ?_⟩
  intro w hw
  have h (g) : χ (w.loc.galMap g) = θ w g := hh _ ⟨w, hw, rfl⟩ g
  constructor
  · intro g hg
    apply LinearMap.ext
    intro x
    change χ (w.loc.galMap g) * x = x
    rw [h, hu w g hg, one_mul]
  · simp [FRep.gFrobRoots, FinPlace.gFrob, h, he]

end Tag

/-!
## Sending with a carrier
-/

namespace Pulse

open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Cycle LocalMaps

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {f : E →+* F} {v : FinPlace E}

/-- Sending the row x with carrier t. -/
def send (t : FinPlace F → Multiset ℂ) (n : ℕ) (x : FinFiber f v → ℂ) : ℂ :=
  ∑ w, x w * (t w.val).powerSum (n / w.val.inertiaDegOf f)

private theorem sum_row {z r t : FinPlace F → Multiset ℂ}
    (h : ∀ w : FinFiber f v, z w.val = (r w.val).tensor (t w.val)) (n : ℕ) :
    ∑ w : FinFiber f v, row z n w = send t n (row r n : FinFiber f v → ℂ) := by
  unfold send
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [row, row]
  split
  · rw [h w, Multiset.powerSum_tensor, mul_assoc]
  · rw [zero_mul]

variable {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

theorem gal_send [IndFrobAPI] {X W : FRep (QpBar p) (AbsGal F)} {g : ClosureHom E F}
    (h : ((X.tensor W).galInd g).UnramifiedAt v) (n : ℕ) :
    (roots ι ((X.tensor W).galInd g) v).powerSum n =
      send (roots ι W) n (row (roots ι X) n : FinFiber g.base v → ℂ) := by
  rw [gal ι _ h]
  refine sum_row (fun w => ?_) _
  unfold roots FRep.gFrobRoots
  rw [FRep.roots_tensor, Multiset.map_tensor _ _ _ (map_mul ι)]

open GlobalLanglandsGroup in
theorem param_send
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] [LocMackey K]
    {e : ClosureHom ℚ F} {r : ClosureHom ℚ E}
    (a : MotionArc K r e) {P Q : Param (ZF K e)}
    (h : (((P * Q).ind a.map).locFin v).Unramified)
    {t : FinPlace F → Multiset ℂ}
    (ht : ∀ w : FinFiber a.f.base v, Q.gFrobRoots w.val = t w.val) (n : ℕ) :
    (((P * Q).ind a.map).gFrobRoots v).powerSum n =
      send t n (row P.gFrobRoots n : FinFiber a.f.base v → ℂ) := by
  rw [param a _ h]
  exact sum_row (fun w => by rw [Param.gFrobRoots_mul, ht w]) _

/-- Rows with given vocabulary, supported on cycles that return. -/
def rows (f : E →+* F) (v : FinPlace E) (n : ℕ) (D : Set ℂ) :
    Set (FinFiber f v → ℂ) :=
  {x | (∀ w, x w ∈ D) ∧ ∀ w, ¬ w.val.inertiaDegOf f ∣ n → x w = 0}

theorem row_mem {r : FinPlace F → Multiset ℂ} {n : ℕ} {D : Set ℂ}
    (h : ∀ w : FinFiber f v, row r n w ∈ D) :
    row r n ∈ rows f v n D :=
  ⟨h, fun _ hn => ite_eq_right hn⟩

private theorem read {D : Set ℂ} {ζ : ℂ} {k : FinPlace F → ℕ} {t : FinPlace F → Multiset ℂ}
    (ht : ∀ w : FinFiber f v, t w.val = {(ζ ^ k w.val) ^ w.val.inertiaDegOf f})
    {n : ℕ} {x} (hx : x ∈ rows f v n D) :
    send t n x = ∑ w, x w * (ζ ^ n) ^ k w.val := by
  unfold send
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hn : w.val.inertiaDegOf f ∣ n
  · rw [ht w, Multiset.powerSum, Multiset.map_singleton, Multiset.sum_singleton,
      ← pow_mul, Nat.mul_div_cancel' hn, pow_right_comm]
  · rw [hx.2 w hn, zero_mul, zero_mul]

open _root_.Polynomial

open Classical in
/-- The entries of a row, times a scaling factor c, filed by power and place.
Zero everywhere else. -/
def pad (c : ℂ) (n : ℕ) (x : FinFiber f v → ℂ) (m : ℕ) (u : FinPlace F) : ℂ :=
  ∑ w, if n = m ∧ w.val = u then c * x w else 0

theorem pad_injective {c : ℂ} (hc : c ≠ 0) (n : ℕ) {x y : FinFiber f v → ℂ}
    (h : pad c n x = pad c n y) : x = y := by
  classical
  funext w
  apply mul_left_cancel₀ hc
  simpa [pad, Subtype.val_injective.eq_iff] using congr_fun (congr_fun h n) w.val

/-- A single carrier for all the specified places and powers. We get a
single reader, taking just a scalar, recovering the entire padded row. -/
theorem encode [GrunwaldAPI] (f : E →+* F) (s : Set (FinPlace E)) (hs : s.Finite)
    (N : ℕ) (c : FinPlace E → ℕ → ℂ)
    (D : FinPlace E → ℕ → Set ℂ) (hD : ∀ v n, (D v n).Finite) :
    ∃ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 ∧ Y.OpenKer ∧
      (∀ u, u.restrict f ∈ s → Y.UnramifiedAt u) ∧
      ∃ reader : ℂ → ℕ → FinPlace F → ℂ,
        ∀ v ∈ s, ∀ n ∈ Set.Ioc 0 N, ∀ x ∈ rows f v n (D v n),
          reader (c v n * send (roots ι Y) n x) = pad (c v n) n x := by
  classical
  obtain ⟨k, hk⟩ := Tag.spacing (FinPlace F) N
  let poly (v) (n) (x : FinFiber f v → ℂ) :=
    ∑ w, monomial (n * k w.val) (c v n * x w)
  -- Choose a root of unity for which evaluations give back polynomials
  -- across the vocabularies.
  let S := ⋃ v ∈ s, ⋃ n ∈ Set.Ioc 0 N,
    poly v n '' (Set.univ.pi fun _ => D v n)
  have hS : S.Finite :=
    hs.biUnion fun v _ => (Set.finite_Ioc _ _).biUnion fun n _ =>
      (Set.Finite.pi (fun _ => hD v n)).image _
  obtain ⟨q, hp, ζ, hζ, rd, hrd⟩ := Tag.choose_pair hS
  -- Realize a choice of tags compatible with returns: residue degree
  -- in exponent so a returning power reads (ζ ^ n) ^ k.
  let z (u) := (ζ ^ k u) ^ u.inertiaDegOf f
  have hz (u) : z u ^ q = 1 := by
    unfold z
    rw [← pow_mul ζ, pow_right_comm, hζ, one_pow]
  have ht : ((FinPlace.restrict · f) ⁻¹' s).Finite :=
    hs.preimage' fun v _ => FinPlace.finite_fiber f v
  obtain ⟨Y, hd, ho, hY⟩ := Tag.realize ι hp z hz ht
  -- Decode coefficients to get the padded rows
  refine ⟨Y, hd, ho, fun u hu => (hY u hu).1,
    fun a m u => if m ∈ Set.Ioc 0 N then (rd a).coeff (m * k u) else 0, ?_⟩
  intro v hv n hn x hx
  have hr (w : FinFiber f v) : roots ι Y w.val = {z w.val} := by
    apply (hY w.val _).2
    rw [Set.mem_preimage, w.property]
    exact hv
  have hmem : poly v n x ∈ S :=
    Set.mem_iUnion₂.mpr ⟨v, hv, Set.mem_iUnion₂.mpr ⟨n, hn, x, fun w _ => hx.1 w, rfl⟩⟩
  have he : c v n * send (roots ι Y) n x = (poly v n x).eval ζ := by
    rw [read hr hx]
    simp only [poly, Finset.mul_sum, eval_finsetSum, eval_monomial, pow_mul, mul_assoc]
  rw [he]
  funext m u
  by_cases hm : m ∈ Set.Ioc 0 N
  · simp only [ite_eq_left hm, hrd _ hmem]
    simp only [poly, finsetSum_coeff, coeff_monomial, hk n hn m hm, pad]
  · have : n ≠ m := by rintro rfl; exact hm hn
    simp [hm, pad, this]

end Pulse

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
