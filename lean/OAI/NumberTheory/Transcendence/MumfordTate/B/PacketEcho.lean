module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketSignals
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketDispatch

/-!
# Echo

Reading letters in the window. Cancel the vertical shift against
the value returned on the receipt; this works because the deformation
is aligned to the p-adic readings modulo bounded error. We then
produce `Test.Echo` using the local and vertical results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Deep MeasureET Curves L Arith.Local

variable {T F U : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    [Fintype U] [DecidableEq U] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes} {l : ℕ} [NeZero l]
    {m j : ℕ} {K : ℝ}

local notation "G" => PX.BTGauss p l
local notation "E" => F ⊕ T
local notation "𝕄" => Matrix E E G

namespace Test
variable (s : Test p T U) (d : Offset s.c s.α K m)

lemma reads_iff {D : Type} [CommRing D] [Algebra ℚ D]
    (P : Matrix T T D) (j : ℚ_[p] →+* D) (t : D) :
    s.Reads P j t ↔ ∀ i,
      (algebraMap ℚ D ∘ s.S.q (Windows.row i)) ⬝ᵥ
        (P *ᵥ (algebraMap ℤ D ∘ s.v)) =
        j (readings (s.c : ℚ_[p]) i) * t ^ s.r := by
  rw [Reads,funext_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,
    show j (readings (s.c : ℚ_[p]) i) = readings (j s.c) i by
      cases i; rfl; exact map_one _]
  rfl

def LitSlot (η : Cyclo p qbar) (X : Sys ⊥ T) : Prop :=
  ∀ ι, s.Reads (X.pp p ι).val (pSlot ι) (tSlot η ι)

variable (u : Seed R p) {X : Sys ⊥ T} {r : Reader R p} {P : Table R p l}

lemma reads_table (hs : s.LitSlot u.η X) (h : Correct X r P)
    (g : Event R p) (xs : PX.XRoot p) :
    s.Reads (P g xs).toBlocks₂₂ (algebraMap ℚ_[p] G) ((u.e g).t (integers (PX.C p)) l) :=
  (s.reads_iff ..).mpr fun i =>
    h.detect _ _ u.η _ _ s.even (fun ι => (s.reads_iff ..).mp (hs ι) i) g xs

omit [DecidableEq F] [NeZero l] in
lemma pulse_test (H : 𝕄) (ε : G)
    (h : s.Reads H.toBlocks₂₂ (algebraMap ℚ_[p] G) ε) (i : Windows) :
    (s.S.Q G *ᵥ (s.pulse d H ∘ Sum.inr)) (Windows.row i) =
      algebraMap _ G d.u * (ε^s.r * readings (algebraMap ℚ_[p] G s.c) i) := by
  have he : s.pulse d H ∘ Sum.inr =
      algebraMap _ G d.u • (H.toBlocks₂₂ *ᵥ s.vec G) := by
    ext j
    simp [pulse,column,mulVec,dotProduct,Fintype.sum_sum_type,toBlocks₂₂]
    exact Algebra.smul_def ..
  rw [he,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact congrArg (_ * ·) (congrFun h i)

omit [DecidableEq F] in
lemma vector_bound (H : 𝕄) (ε : G)
    (h : s.Reads H.toBlocks₂₂ (algebraMap ℚ_[p] G) ε) (he : ‖ε‖ ≤ 1) (i : E) :
    ‖s.W.vector (s.S.bias d.u d.v) (algebraMap _ G)
      (s.wave d H) ε i + s.pulse d H i‖ ≤ 1 := by
  rcases i with i|i
  · change ‖-s.pulse d H (.inl i) + _‖ ≤ 1
    simp
  let z := s.W.z (s.S.bias d.u d.v) (algebraMap _ G) (s.wave d H ∘ Sum.inr) ε
    + s.pulse d H ∘ Sum.inr
  change ‖z i‖ ≤ 1
  have hz (j) : ‖(s.S.Q G *ᵥ z) j‖ ≤ 1 := by
    rw [show z = (s.S.warp s.r).z _ _ _ _ + _ from rfl,
      mulVec_add,s.S.warp_read,Pi.add_apply]
    rcases j with ⟨⟨⟩⟩|(_|j)
    · rw [show Sum.inl () = Windows.row (.inl ()) from rfl,s.pulse_test d H ε h]
      change ‖-(ε^s.r * algebraMap _ G d.v) + _ * (_ * algebraMap ℚ_[p] G s.c)‖ ≤ 1
      rw [mul_left_comm (algebraMap _ G d.u), ← mul_neg, ← mul_add,
        neg_add_eq_sub, ← neg_sub (algebraMap _ G d.v), g_rat, g_rat, ← map_mul, ← map_sub]
      apply (norm_mul_le ..).trans
      rw [norm_neg,g_qp]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) he))).trans d.level
    · rw [show Sum.inr (Sum.inl ()) = Windows.row (.inr ()) from rfl,s.pulse_test d H ε h]
      change ‖-(ε^s.r * algebraMap _ G d.u) + _ * (_ * 1)‖ ≤ 1
      rw [mul_one,mul_comm,neg_add_cancel]
      simp
    · change ‖-(s.S.Q G *ᵥ (s.pulse d H ∘ Sum.inr)) (freeRow j) + _‖ ≤ 1
      simp [freeRow]
  have he' j : ‖s.S.E G i j‖ ≤ 1 := by
    obtain ⟨a,ha⟩ := s.S.integral i j
    rw [Screen.E,Matrix.map_apply,ha,map_intCast]
    exact g_int _
  rw [← one_mulVec z, ← s.S.EQ, ← mulVec_mulVec]
  exact (g_dot zero_le_one zero_le_one he' hz).trans (by simp)

private lemma barcode (a : ℤ_[p]) (z : ZMod (p.val^m))
    (hz : PadicInt.toZModPow m ((d.x : ℤ_[p]) * a) = z) :
    ‖algebraMap ℚ G (QZ.rep (QZ.ofZMod _ z)) -
      algebraMap ℚ G d.u * algebraMap ℤ_[p] G a‖ ≤ 1 := by
  have ha : algebraMap ℤ_[p] G a = algebraMap ℚ_[p] G a :=
    IsScalarTower.algebraMap_apply _ _ _ a
  rw [g_rat,g_rat,ha,← map_mul,← map_sub,g_qp,QZ.rep_ofZMod]
  push_cast
  rw [div_sub' (NeZero.ne _),← mul_assoc,
    show (p.val : ℚ_[p])^m * d.u = d.x by exact_mod_cast d.den_u,
    norm_div,norm_pow,Padic.norm_p,inv_pow,div_le_one (by
      have : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
      positivity)]
  have := (Deviation.norm_level m ((z.val : ℤ_[p]) - (d.x : ℤ_[p]) * a)).mpr (by
    rw [map_sub,hz,map_natCast,ZMod.natCast_zmod_val,sub_self])
  push_cast at this
  exact this

def code (a : E → ℤ_[p]) : ZMod (p.val^m) :=
  (PadicInt.toZModPow m ∘ a) ⬝ᵥ s.ink F m d.x
lemma code_pulse (h : Correct X r P) (g : Event R p) (xs : PX.XRoot p) :
    ‖algebraMap ℚ G (QZ.rep (QZ.ofZMod _ (s.code d (r g)))) -
      (fun i => xs.eval l (PX.eval p (C.rd i))) ⬝ᵥ s.pulse d (P g xs)‖ ≤ 1 := by
  rw [pulse,dotProduct_smul,smul_eq_mul,dotProduct_mulVec,h.reader,
    ← s.map_column (algebraMap ℤ_[p] G), ← RingHom.map_dotProduct]
  exact barcode _ _ _ _ (by
    rw [map_mul,map_intCast,RingHom.map_dotProduct,s.map_column,code,ink,dotProduct_smul,
      smul_eq_mul])

variable {t : Tag C p m} {S : Stamp R p m j t.A}

lemma code_receipt (hl : s.Letter (address r) d t S) (g : Event R p)
    (z : ZMod (p.val^m)) :
    (s.cloud d u P S).ev g (Polynomial.C (PX.evalCusp p (t.mark.J z))) =
      if z = s.code d (r g) then 1 else 0 := by
  have he (x : PX.K p) (a : t.A) :
      S.sheet g (TensorProduct.tmul _ x a) =
        algebraMap _ (PX.C p) x * (S.route g).val a := by
    rw [show TensorProduct.tmul _ x a = x • PX.ι p t.A a by
      simp [PX.ι,TensorProduct.smul_tmul'], map_smul,S.sheet_ι,Algebra.smul_def]
  rw [s.ev_C,PX.evalCusp,map_sum]
  simp_rw [he]
  have hh := hl.receipt.read z g
  change (∑ i, algebraMap _ (PX.C p) (PX.eval p _) * (S.route g).val _) =
    if s.code d (r g) = z then 1 else 0 at hh
  rw [hh]
  simp only [eq_comm (a := z)]
  split
  · exact map_one _
  · exact map_zero _

lemma cancels (hs : s.LitSlot u.η X) (h : Correct X r P)
    (hl : s.Letter (address r) d t S) {c : ℕ} (hc : (1 : ℝ) ≤ c)
    (hc' : ∀ i, ‖PX.eval p (C.rd i)‖ ≤ c) :
    t.Cancels s.W (s.cloud d u P S) c := by
  refine ⟨hl.receipt.decays,fun g =>
    ⟨_,s.code_receipt d u hl g,?_⟩⟩
  rw [Tag.reading,s.scalar,s.ev_X,hl.bias]
  let xs := u.alphabet g
  let a := fun i => xs.eval l (PX.eval p (C.rd i))
  let H := P g xs
  let ε : G := (u.e g).t (integers (PX.C p)) l
  let v := s.W.vector (s.S.bias d.u d.v) (algebraMap _ G) (s.wave d H) ε
  change ‖a ⬝ᵥ v + _‖ ≤ (c : ℝ)
  have hadd (a b c : G) : a + c = (a+b) + (c-b) := by abel
  rw [hadd _ (a ⬝ᵥ s.pulse d H),← dotProduct_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_
    ((s.code_pulse d h g xs).trans hc))
  exact (g_dot (zero_le_one.trans hc) zero_le_one
    (fun i => (xs.norm_eval ..).le.trans (hc' i))
    (s.vector_bound d H ε (s.reads_table u hs h g xs)
      ((PX.window p l).norm_t (u.w g)))).trans (mul_one _).le

lemma echo [VerticalPoles] [PX.Jumps] (hs : s.LitSlot u.η X)
    (ht : ∀ l [NeZero l], ∃ P : Table R p l, Correct X r P) :
    s.Echo (address r) := by
  let D j := p.val ^ (rate T F + 2*j)
  obtain ⟨J,hJ,hscale⟩ := N.exists_scale p (D 0)
  refine ⟨J,PX.flavor p C.line,hJ,VerticalPoles.vertical p C.toBase,?_⟩
  intro K l inst
  obtain ⟨P,h⟩ := ht l
  obtain ⟨M,hM,hgood⟩ := h.good u s
  obtain ⟨c₁,hc₁⟩ := hscale (PX.window p l) (D J) M hM
  obtain ⟨c₂,hc₂⟩ := h.hasPoles u s
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => ‖PX.eval p (C.rd i)‖)).bddAbove
  obtain ⟨c,hc⟩ := exists_nat_ge (max (max 1 B) (max (c₁ : ℝ) c₂))
  simp only [max_le_iff,Nat.cast_le] at hc
  obtain ⟨⟨hc,hBc⟩,h₁,h₂⟩ := hc
  refine ⟨c, by exact_mod_cast hc, (Filter.eventually_gt_atTop 0).mono ?_⟩
  intro m hm A₀ S₀ d t S hl
  obtain ⟨fair,tr⟩ := hc₁ _ _ (hgood d S S₀) hm (S.size_pow rfl) (S₀.size_pow (zero_mul m).symm)
  exact ⟨_,s.cancels d u hs h hl hc (fun i => (hB ⟨i,rfl⟩).trans hBc),
    tr.mono h₁,fair.mono h₁,(hc₂ d S).mono h₂⟩

end Test
end OAI.NumberTheory.Transcendence.MumfordTate.B
