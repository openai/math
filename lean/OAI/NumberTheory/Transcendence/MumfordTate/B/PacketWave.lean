module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketPlace
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketLetter
public import OAI.NumberTheory.Transcendence.Deep.N.Station

/-!
# Vertical shift and its size and modulus

The bottom and free-row coordinates indeed shift to cancel the
transported column there. We use entrywise estimates in the window
ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Deep MeasureET Curves L Arith.Local

variable {T F U : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    [Fintype U] [DecidableEq U] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes} {l : ℕ} [NeZero l]

local notation "G" => PX.BTGauss p l
local notation "E" => F ⊕ T
local notation "𝕄" => Matrix E E G

variable {m : ℕ} {K : ℝ}

lemma g_qp (a : ℚ_[p]) : ‖algebraMap _ G a‖ = ‖a‖ := by rw [norm_algebraMap,norm_one,mul_one]

lemma g_zp (a : ℤ_[p]) : ‖algebraMap _ G a‖ = ‖(a : ℚ_[p])‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], g_qp]
  rfl

omit [NeZero l] in
lemma g_rat (q : ℚ) : algebraMap _ G q = algebraMap ℚ_[p] G q :=
  DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ G)
    ((algebraMap ℚ_[p] G).comp (Rat.castHom _))) q

lemma g_int (x : ℤ) : ‖(x : G)‖ ≤ 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] G), g_qp]
  exact Padic.norm_int_le_one _

omit [NeZero l] in
lemma g_dot {I : Type} [Fintype I] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : I → G} (hx : ∀ i, ‖x i‖ ≤ a) (hy : ∀ i, ‖y i‖ ≤ b) :
    ‖x ⬝ᵥ y‖ ≤ a*b :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) (fun i _ =>
    (norm_mul_le ..).trans (mul_le_mul (hx i) (hy i) (norm_nonneg _) ha))

lemma Offset.g_bound {c : ℤ_[p]} {α : ℂ} (d : Offset c α K m) :
    ‖algebraMap _ G d.u‖ ≤ (p.val : ℝ)^m := by
  rw [g_rat,g_qp]
  apply (inv_mul_le_one₀ (pow_pos (by exact_mod_cast p.prop.pos) _)).mp
  rw [← inv_pow,← Padic.norm_p,← norm_pow,← norm_mul,
    show (p.val : ℚ_[p])^m * d.u = d.x by exact_mod_cast d.den_u]
  exact Padic.norm_int_le_one _

namespace Test

variable (s : Test p T U) (d : Offset s.c s.α K m)

def pulse (H : 𝕄) : E → G :=
  algebraMap _ G d.u • (H *ᵥ s.column F G)

/-- Shifts. -/
def wave (H : 𝕄) : F ⊕ U → G :=
  Sum.elim (fun i => -s.pulse d H (.inl i)) (fun i =>
    -(s.S.Q G *ᵥ (s.pulse d H ∘ Sum.inr)) (freeRow i))

section
omit [DecidableEq F]

omit [NeZero l] in
lemma wave_sub (H H' : 𝕄) (i) : s.wave d H i - s.wave d H' i = s.wave d (H-H') i := by
  have h : s.pulse d (H-H') = s.pulse d H - s.pulse d H' := by
    rw [pulse,sub_mulVec,smul_sub]
    rfl
  cases i <;> simp only [wave,h,Sum.elim_inl,Sum.elim_inr, Pi.sub_apply, neg_sub_neg,
    neg_sub, Function.comp_def]
  rw [show (fun i => s.pulse d H (.inr i) - s.pulse d H' (.inr i)) =
    (s.pulse d H ∘ Sum.inr) - s.pulse d H' ∘ Sum.inr from rfl,
    mulVec_sub,Pi.sub_apply,neg_sub]
  rfl
omit [Fintype F] in
lemma map_column {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    f ∘ s.column F A = s.column F B := by
  funext i
  cases i with
  | inl _ => exact map_zero _
  | inr _ => exact map_intCast ..

omit [NeZero l] in
lemma map_wave (H : 𝕄) (f : G →+* G) :
    s.wave d (H.map f) = f ∘ s.wave d H := by
  have fa (a : ℚ) : f (algebraMap _ G a) = algebraMap _ G a :=
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ G)) (algebraMap ℚ G)) _
  have h : f ∘ s.pulse d H = s.pulse d (H.map f) := by
    rw [pulse,cast_vsmul,cast_mulVec,s.map_column,fa]
    rfl
  funext i
  cases i <;> simp only [wave, ← h, Function.comp_apply,Sum.elim_inl,Sum.elim_inr,map_neg]
  rw [f.map_mulVec,show (s.S.Q G).map f = s.S.Q G from Matrix.ext (fun _ _ => fa _)]
  rfl

omit [Fintype F] in
lemma column_bound (i) : ‖s.column F G i‖ ≤ 1 := by
  cases i with
  | inl _ => change ‖(0 : G)‖ ≤ 1; simp
  | inr _ => exact g_int _

lemma wave_bound (H : 𝕄) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ i j, ‖s.S.Q G i j‖ ≤ a)
    (hh : ∀ i j, ‖H i j‖ ≤ b) (i) :
    ‖s.wave d H i‖ ≤ a * ((p.val : ℝ)^m * b) := by
  have hp (j) : ‖s.pulse d H j‖ ≤ (p.val : ℝ)^m * b := by
    rw [pulse,Pi.smul_apply,smul_eq_mul]
    refine (norm_mul_le ..).trans (mul_le_mul d.g_bound ?_ (norm_nonneg _) (by positivity))
    simpa only [mul_one] using! g_dot hb zero_le_one (hh j) s.column_bound
  cases i <;> simp only [wave,Sum.elim_inl,Sum.elim_inr,norm_neg]
  · exact (hp _).trans (le_mul_of_one_le_left (by positivity) ha)
  · exact g_dot (zero_le_one.trans ha) (by positivity) (hq _) (fun _ => hp _)

end

variable (u : Seed R p) (P : Table R p l)
    {A : Cover C.line} {j : ℕ} (S : Stamp R p m j A)

abbrev family : N.Family (PX.window p l) A (F ⊕ U) where
  Event := Event R p
  w := u.w
  sheet := S.sheet
  shift g := s.wave d (P g (u.x g))

end Test

namespace Correct

variable {X : Sys ⊥ T} {r : Reader R p} {P : Table R p l}
    (h : Correct X r P) (u : Seed R p)

private lemma proj_bound {x y : ZHat} (he : ZHat.mod (p.val^m) x = ZHat.mod (p.val^m) y) :
    ‖algebraMap _ G (ZHat.proj p x) - algebraMap _ G (ZHat.proj p y)‖ ≤ N.δ p m := by
  rw [← map_sub,g_zp]
  rw [ZHat.mod_prime_pow,ZHat.mod_prime_pow] at he
  exact (Deviation.norm_level ..).mpr (by rw [map_sub,sub_eq_zero]; exact he)

include h

lemma close_pre {b : ℝ} (hb : 0 ≤ b) (bound : ∀ g xs i j, ‖P g xs i j‖ ≤ b)
    (g) {k k'} (hk : R.rhoMod (p.val^m) k = R.rhoMod (p.val^m) k') (xs i j) :
    ‖P (R.pre g k) xs i j - P (R.pre g k') xs i j‖ ≤ b * N.δ p m := by
  rw [h.pre,h.pre,← Matrix.sub_apply,← Matrix.mul_sub]
  refine g_dot hb (N.δ_pos ..).le (bound g xs i) ?_
  exact fun i' => proj_bound (congrArg (fun W => W.val i' j) hk)

lemma modulus :
    ∃ b : ℝ, 1 ≤ b ∧ (∀ g xs i j, ‖P g xs i j‖ ≤ b) ∧
      ∀ {m A₀} (S₀ : Stamp R p m 0 A₀) {g g'}, S₀.sheet g = S₀.sheet g' →
        ∀ {n}, n ≤ m → (u.w g).Near (u.w g') n →
        ∀ i j, ‖P g (u.x g) i j - P g' (u.x g') i j‖ ≤ b * N.δ p n := by
  obtain ⟨b,hb⟩ := h.bound
  obtain ⟨c,hc⟩ := h.lip
  let a := max (max 1 b) c
  have ha : 1 ≤ a := le_max_of_le_left (le_max_left ..)
  have ha' := zero_le_one.trans ha
  have bd (g xs i j) : ‖P g xs i j‖ ≤ a :=
    (hb ..).trans (le_max_of_le_left (le_max_right ..))
  refine ⟨a,ha,bd,?_⟩
  intro m A₀ S₀ g g' hs n hn he i j
  rw [← sub_add_sub_cancel _ (P g' (u.x g) i j)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · obtain ⟨γ⟩ := R.nonempty (.gauss _ p)
    obtain ⟨k,rfl⟩ := (R.bijective_pre γ).surjective g
    obtain ⟨k',rfl⟩ := (R.bijective_pre γ).surjective g'
    exact (h.close_pre ha' bd γ ((S₀.sheet_pre u ..).mp hs).1 ..).trans
      (mul_le_mul_of_nonneg_left (N.δ_anti _ hn) ha')
  · refine (hc g' (u.x g) (u.x g') n he.1 i j).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (N.δ_pos ..).le

lemma turn (g : Event R p) (τ : PX.localGal p) :
    P (Event.turn g τ) (u.x (Event.turn g τ)) =
      (P g (u.x g)).map ((PX.window p l).act τ) := by
  rw [Event.turn,u.x_change]
  exact h.gal _ (N.gal_isometry τ) g (u.x g)

lemma good (s : Test p T U) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {K m J A A₀} (d : Offset s.c s.α K m)
      (S : Stamp R p m (J*m) A) (S₀ : Stamp R p m 0 A₀),
      (s.family d u P S).Good J m M S₀.sheet := by
  obtain ⟨b,hb,bd,lip⟩ := h.modulus u
  have hb' := zero_le_one.trans hb
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i : Axes U × T => ‖s.S.Q G i.1 i.2‖)).bddAbove
  have hq i j : ‖s.S.Q G i j‖ ≤ max 1 a := le_max_of_le_right (ha ⟨(i,j),rfl⟩)
  refine ⟨max 1 a * b, one_le_mul_of_one_le_of_one_le (le_max_left ..) hb,?_⟩
  intro K m J A A₀ d S S₀
  refine ⟨S.sheet_onto,S.sheet_joint S₀ u,?_,?_,?_⟩
  · intro g τ
    refine ⟨_,u.w_turn g τ,S.sheet_turn .., S₀.sheet_turn ..,?_⟩
    change s.wave d _ = _
    rw [h.turn]
    exact s.map_wave ..
  · intro g i
    exact (s.wave_bound d _ (le_max_left ..) hb' hq (bd g (u.x g)) i).trans
      (le_of_eq (by ring))
  · intro g g' hs n hn he i
    dsimp only [Test.family]
    rw [s.wave_sub]
    exact (s.wave_bound d _ (le_max_left ..) (mul_nonneg hb' (N.δ_pos ..).le)
      hq (lip S₀ hs hn he) i).trans (le_of_eq (by ring))

end Correct

end OAI.NumberTheory.Transcendence.MumfordTate.B
