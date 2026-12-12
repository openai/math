module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketLetter
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketRoot
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketGeometry
import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting

/-!
# Sending the packets

The archimedean side. At each certified sheet the label (top component)
is the sum of
* a kernel piece, and
* the test vector times a ticket y, computed from the cyclotomic action.

Representatives of the coefficients independently can be lifted
boundedly; the lift of the kernel piece is invisible to the test rows,
and the ticket spacing gives the strips in the reference row.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open MeasureET Curves L Matrix Filter Arith.Local

variable {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [Fintype F] [DecidableEq F] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes}

namespace Test

/-! ## Splitting -/

variable {s : Test p T U}
variable {A : Cover C.line} {m j : ℕ}

def residual (s : Test p T U) (y : ZMod (p.val^m)) (a : T → ZMod (p.val^m)) :=
  a - y • s.vec _

variable {S : Stamp R p m j A} {M : Mark C (p.val^m) A} {x : ℤ}

def ticket (s : Test p T U) (S : Stamp R p m j A) (x : ℤ) (a : C.Sheet A) : ZMod (p.val^m) :=
  (PadicInt.toZModPow m (cycQ p (R.gal (Function.surjInv S.surjective_orbit a))).val) ^ s.r * x


lemma ticket_orbit (hm : m ≤ j) (σ : R.Γ) :
    s.ticket S x (S.orbit σ) = PadicInt.toZModPow m (cycQ p (R.gal σ)).val ^ s.r * x := by
  rw [ticket, R.cyc_eq_of_rootAct p C.pos.ne' hm
    (congrArg Prod.snd (S.orbit_eq.mp (Function.surjInv_eq _ (S.orbit σ))))]

lemma top_orbit (h : S.Postmark M (s.ink F m x)) (σ : R.Γ) :
    M.top (S.orbit σ) =
      (x : ZMod (p.val^m)) •
        ((ρ (R.gal σ)).val.map (ZHat.mod _) *ᵥ s.vec _) := by
  have := h.label σ
  rw [ink, mulVec_smul,
    ← fromBlocks_toBlocks ((R.rhoMod (p.val^m) σ).val),
    fromBlocks_mulVec, R.rhoMod₂₁, R.rhoMod₂₂, zero_mulVec, zero_add] at this
  exact funext fun i => congrFun this (.inr i)

lemma invariant (hm : m ≤ j) (h : S.Postmark M (s.ink F m x))
    {q a b} (ha : C.Along A q a b) :
    s.ticket S x a = s.ticket S x b ∧ M.top a = M.top b := by
  obtain ⟨σ,rfl⟩ := S.surjective_orbit a
  simp [h.mon ha, ticket_orbit hm, top_orbit h, R.gal_arch]

lemma kernel (hm : m ≤ j) (h : S.Postmark M (s.ink F m x)) (hc : s.CarriesAll ρ)
    (a : C.Sheet A) :
    s.residual (s.ticket S x a) (M.top a) ∈ Set.range (s.ker _).mulVec := by
  obtain ⟨σ,rfl⟩ := S.surjective_orbit a
  have hw := (hc (R.gal σ)).map (PadicInt.toZModPow m)
  rw [Matrix.map_map, show PadicInt.toZModPow m ∘ ZHat.proj p = ZHat.mod _ from
    (funext (ZHat.mod_prime_pow p m)).symm] at hw
  obtain ⟨w, hw⟩ := hw
  refine ⟨(x : ZMod (p.val^m)) • w, ?_⟩
  rw [residual, ticket_orbit hm, top_orbit h, hw, smul_add, smul_smul, mulVec_smul]
  rw [mul_comm _ (x : ZMod (p.val^m)), add_sub_cancel_left]

/-! ## Lifting -/

def fr (y : ZMod (p.val^m)) : ℚ :=
  QZ.rep (QZ.ofZMod _ y)

lemma fr_term (y : ZMod (p.val^m)) (z : ℤ) :
    IsLift ‖z‖ 0 (QZ.ofZMod _ ((z : ZMod (p.val^m)) * y)) (z * fr y) := by
  have : IsLift 1 0 (QZ.ofZMod _ y) (fr y) :=
    IsLift.of_exact (QZ.norm_rep_lt_one _).le (QZ.mk_rep _)
  have := this.zsmul z
  rwa [← map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_one] at this

variable (s)

def combine (y : ZMod (p.val^m)) (w : T → ZMod (p.val^m)) : T → ℚ :=
  fr y • s.vec ℚ + s.ker ℚ *ᵥ (fr ∘ w)

def mass (i : T) : ℝ :=
  ‖s.v i‖ + ∑ j, ‖s.K i j‖

lemma combine_lift (y : ZMod (p.val^m)) (a w : T → ZMod (p.val^m))
    (hw : s.ker _ *ᵥ w = s.residual y a) (i : T) :
    IsLift (s.mass i) 0 (QZ.ofZMod _ (a i)) (s.combine y w i) := by
  obtain rfl : a = y • s.vec _ + s.ker _ *ᵥ w := by rw [hw, residual, add_sub_cancel]
  rw [combine, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm y, mul_comm (fr y), map_add]
  refine (fr_term y (s.v i)).add ?_
  dsimp only [mulVec, dotProduct]
  rw [map_sum]
  exact IsLift.sum (fun j _ => fr_term _ (s.K i j))

lemma combine_ray (ha : s.Arch C.P.val) (y : ZMod (p.val^m)) (w : T → ZMod (p.val^m)) :
    s.S.Ray C s.α (s.A * fr y) (algebraMap ℚ ℂ ∘ s.combine y w) := by
  have h : (s.rows ℂ * C.P.val) *ᵥ (algebraMap ℚ ℂ ∘ s.combine y w) =
      (s.A * fr y) • readings s.α := by
    rw [combine, cast_vadd,cast_vsmul,cast_mulVec, map_vec,map_ker,mulVec_add,
      mulVec_mulVec, ha.kills,zero_mulVec,add_zero, mulVec_smul,
      ← mulVec_mulVec,ha.reads, smul_smul,mul_comm _ s.A]
    rfl
  constructor
  · exact (congrFun h (.inr ())).trans (mul_one _)
  · exact (congrFun h (.inl ())).trans (mul_comm _ _)

def patch (y : ZMod (p.val^m)) (a : T → ZMod (p.val^m)) : T → ℚ :=
  s.combine y (Function.invFun (s.ker _).mulVec (s.residual y a))

variable {K : ℝ}

def tag (S : Stamp R p m j A) (M : Mark C (p.val^m) A) (d : Offset s.c s.α K m) :
    Tag C p m where
  A := A
  mark := M
  d a := s.patch (s.ticket S d.x a) (M.top a)
  b := s.S.bias d.u d.v

lemma fair_lifts {H : ℝ} (hH : ∀ i, s.mass i ≤ H)
    (hc : s.CarriesAll ρ) (hm : m ≤ j)
    (d : Offset s.c s.α K m) (h : S.Postmark M (s.ink F m d.x))
    (a : C.Sheet A) (i : T) :
    IsLift H 0 (QZ.ofZMod _ (M.top a i)) ((s.tag S M d).d a i) :=
  (s.combine_lift (s.ticket S d.x a) _ _
    (Function.invFun_eq (kernel hm h hc a)) i).mono (hH i)

lemma band (ha : s.Arch C.P.val) (S : Stamp R p m j A) (M : Mark C (p.val^m) A)
    (d : Offset s.c s.α K m) :
    s.S.Band C s.α s.A (s.tag S M d) (fr ∘ s.ticket S d.x) :=
  fun _ => s.combine_ray ha _ _

variable {J : ℕ}

variable (K) in
lemma fair (hc : s.CarriesAll ρ) (hJ : 0 < J) :
    ∃ H : ℝ, 8 ≤ H ∧ ∀ {m : ℕ} {A : Cover C.line}
      {S : Stamp R p m (J*m) A} {M : Mark C (p.val^m) A}
      (d : Offset s.c s.α K m), S.Postmark M (s.ink F m d.x) →
        (s.tag S M d).Fair H := by
  obtain ⟨H₁,h₁⟩ := (Set.finite_range s.mass).bddAbove
  obtain ⟨H₂,h₂,tiny⟩ := s.S.bias_tiny (c := s.c) (α := s.α) (D := K)
  let q := p.val ^ (rate T F + 2*J)
  obtain ⟨H,h8,h1,h2,hq⟩ : ∃ H : ℝ, 8 ≤ H ∧ H₁ ≤ H ∧ H₂ ≤ H ∧ q ≤ H :=
    ⟨max (max 8 H₁) (max H₂ q), by simp⟩
  refine ⟨H,h8,?_⟩
  intro m A S M d post
  have hm : m ≤ J*m := Nat.le_mul_of_pos_left _ hJ
  refine ⟨S.regular, ?_, s.fair_lifts (fun i => (h₁ ⟨i,rfl⟩).trans h1) hc hm d post,
    ?_, (tiny d).trans ?_, s.S.bias_den d⟩
  · change (A.deg:ℝ) ≤ _
    have bound : A.deg ≤ q ^ m := by
      dsimp [q]
      rw [← pow_mul, add_mul, mul_assoc]
      exact S.size
    rw [mul_comm, Real.exp_nat_mul]
    exact (show (A.deg:ℝ) ≤ (q:ℝ)^m by exact_mod_cast bound).trans
      (pow_le_pow_left₀ (by positivity) (hq.trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp H))) m)
  · intro path a b ha
    obtain ⟨he,he'⟩ := invariant hm post ha
    exact congrArg₂ s.patch he he'
  · refine (mul_le_of_le_one_right h₂ (Real.exp_le_one_iff.mpr ?_)).trans h2
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)

lemma strips (hp : Function.Surjective (cycQ p)) (hJ : 0 < J) (k : ℕ) :
    ∀ᶠ m in atTop, ∀ {A : Cover C.line} (S : Stamp R p m (J*m) A)
      (d : Offset s.c s.α K m), Strips (p.val^k) (fr ∘ s.ticket S d.x) := by
  filter_upwards [eventually_ge_atTop k, offset_room (c := s.c) (α := s.α) (D := K) s.pos k]
    with m hkm room A S d
  have hm : m ≤ J*m := Nat.le_mul_of_pos_left _ hJ
  simp only [Function.comp_def, fr, QZ.rep_ofZMod, Nat.cast_pow]
  refine strips_of_room _ _ ?_ ?_ k hkm (room d)
  · intro a
    obtain ⟨σ,rfl⟩ := S.surjective_orbit a
    exact ⟨cycQ p (R.gal σ) ^ s.r, by rw [ticket_orbit hm, Units.val_pow_eq_pow_val,map_pow]⟩
  · intro v
    obtain ⟨τ,rfl⟩ := hp v
    obtain ⟨π,hπ⟩ := S.orbit_perm (R.sectionGal τ)
    refine ⟨π,fun a => ?_⟩
    obtain ⟨σ,rfl⟩ := S.surjective_orbit a
    rw [hπ, ticket_orbit hm,ticket_orbit hm, map_mul, R.gal_sectionGal,
      map_mul,Units.val_mul,map_mul,mul_pow,mul_assoc]

end Test

public theorem LetterTheorem.assemblyStep : LetterTheorem := by
  intro T U F _ _ _ _ _ _ C ρ R p s D bad J hp ha hc supply hJ
  obtain ⟨K,_,freq⟩ := exists_offset s.c s.α s.apart
  obtain ⟨H,h8,fair⟩ := s.fair (R := R) K hc hJ
  refine ⟨H,K,le_trans (by norm_num) h8,frequently_atTop.mpr fun a => ?_⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt a p.2.one_lt
  have pos : 0 < p.val^k := pow_pos p.2.pos k
  refine ⟨_,hk.le,fun w N hN => ?_⟩
  have hg := s.S.good C s.c s.α K s.pos s.ne (le_trans (by norm_num) h8) pos hN
  have ht := s.S.terminal C s.c s.α K s.pos pos w hN
  have hs := s.strips (K := K) (R := R) hp hJ k
  refine (freq.and_eventually (hs.and (hg.and ht))).mono ?_
  rintro m ⟨⟨d⟩,slices,good,term⟩
  obtain ⟨A,M,S,post,receipt,model⟩ := supply m (J*m) (s.ink F m d.x)
  have h := fair d post
  have b := s.band ha S M d
  exact ⟨d,s.tag S M d,S,⟨rfl,receipt⟩,h,good _ d _ h b (slices S d) rfl,
    (term _ d _ _ b rfl).mono pos (by norm_num) h8,model⟩

end OAI.NumberTheory.Transcendence.MumfordTate.B
