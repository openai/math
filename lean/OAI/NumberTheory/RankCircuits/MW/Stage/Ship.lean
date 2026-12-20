/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Tariff
public import OAI.NumberTheory.RankCircuits.MW.Stage.Width

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Tariff

variable {z : Station}

/-- Matrix shipment. -/
def Ship (D : Tariff z.k) (M : z.mat) : Prop :=
  M ≠ 0 → 0 ≤ D.deg ∧ ∀ (t : ℝˢ) (b : z.k.K), 0 ≤ t → (arch t - D).Cost b →
    z.OK (b • M) ∧ z.ht (b • M) ≤ t / z.n

namespace Ship
variable {D E : Tariff z.k} {M : z.mat}

theorem mono (h : Ship D M) (e : D ≤ E) : Ship E M :=
  fun n => ⟨(h n).1.trans (deg_mono e), fun t b ht hb =>
    (h n).2 t b ht (hb.mono (sub_le_sub_left e _))⟩

theorem scalar {a : z.k.K} (h : D.Cost a) : Ship D (z.scalar a) := by
  intro n
  refine ⟨h.deg_nn ?_,?_⟩
  · intro e; apply n; rw [e]; standardize; simp
  intro t b ht hb
  obtain ⟨w,p,_⟩ := cost_arch.mp (by simpa using hb.mul h : (arch t).Cost (b*a))
  rw [show b • z.scalar a = z.scalar (b*a) by standardize; exact smul_smul ..,
      z.ht_scalar_eq]
  exact ⟨z.ok_scalar w, div_le_div_of_nonneg_right (p ht) (by trop)⟩

theorem smul {a : z.k.K} (h : Ship D M) (p : E.Cost a) :
    Ship (D+E) (a • M) := by
  intro n
  have an : a ≠ 0 := by intro e; apply n; rw [e]; standardize; simp
  have mn : M ≠ 0 := by intro e; apply n; rw [e]; standardize; simp
  refine ⟨by rw [deg_add]; exact add_nonneg (h mn).1 (p.deg_nn an),?_⟩
  intro t b ht k
  rw [show b • a • M = (b*a) • M by standardize; exact smul_smul ..]
  exact (h mn).2 _ _ ht ((k.mul p).mono (by apply le_of_eq; abel))

theorem price_of_clear {t : ℝˢ} {a : z.k.K} (n : a ≠ 0) (p : (arch t).Cost a)
    (ok : z.OK (a • M)) (b : z.ht (a • M) ≤ t / z.n) :
    z.price M ≤ t / z.n := by
  obtain ⟨w,e,k⟩ := cost_arch.mp p
  have f := z.finite
  have np := z.n_pos
  have c := e (k n)
  standardize with n w ok b f c np
  let := f
  exact div_le_div_of_nonneg_right
    (Clear.rowPrice_le ⟨n,w,ok,c,(div_le_div_iff_of_pos_right (by positivity)).mp b⟩)
    (by positivity)

theorem price [PlaceAPI] (h : Ship D M) (d : 0 ≤ D) :
    z.price M ≤ (D.deg + hurdle z.k) / z.n := by
  obtain ⟨a,n,p⟩ := small (arch (D.deg + hurdle z.k) - D) (by simp)
  have p' := p.mono (sub_le_self _ d)
  have t : 0 ≤ D.deg + hurdle z.k := by simpa using p'.deg_nn n
  by_cases m : M = 0
  · rw [m]; trop
  obtain ⟨ok,b⟩ := (h m).2 _ _ t p
  exact price_of_clear n p' ok b

end Ship

theorem hurdle_bounds (z : Station) : 0 ≤ hurdle z.k ∧ z.u.Mod (hurdle z.k) := by
  have eq : hurdle z.k = 100*(1+hlog z.k.dg)^2 + z.k.rd := by standardize; rfl
  rw [eq]
  trop [z.fits.log_dg,z.fits.rd]

namespace Stage
open scoped Bounds

variable (S : Stage z)

/-- Divisor arithmetic units normalized by N. -/
@[internal] def amount (D : Tariff z.k) : ℝˢ := D.deg / S.N

@[internal] def band (_S : Stage z) (D : Tariff z.k) : ℝˢ := D.deg / z.n

theorem price_ratio (t : ℝˢ) : S.u * (t / z.n) = t / S.N := by
  unfold N; field_simp [S.unit.1.ne']

theorem amount_eq (D) : S.amount D = S.u * S.band D := (S.price_ratio _).symm

@[simp] theorem amount_zero : S.amount 0 = 0 := by simp [amount]
@[simp] theorem amount_add (D E) : S.amount (D+E) = S.amount D + S.amount E := by simp [amount,add_div]
@[simp] theorem amount_sub (D E) : S.amount (D-E) = S.amount D - S.amount E := by simp [amount,sub_div]
@[simp] theorem amount_neg (D) : S.amount (-D) = -S.amount D := by simp [amount,neg_div]
@[simp] theorem amount_arch (r) : S.amount (arch r) = r/S.N := by simp [amount]

theorem amount_mono {D E} (h : D ≤ E) : S.amount D ≤ S.amount E :=
  div_le_div_of_nonneg_right (deg_mono h) S.N_pos.le
theorem amount_nn {D} (h : 0 ≤ D) : 0 ≤ S.amount D := by simpa using S.amount_mono h

theorem hurdle_tiny : hurdle z.k / S.N ≺ₐ[S.r.v] 1 := by trop [hurdle_bounds z]

/-- Modest absolute tariff through the working precision. -/
structure Modest (D : Tariff z.k) : Prop where
  amount : S.r.Mod (S.amount D)
  pos : S.r.Mod (S.amount D.posD)

variable {S} {D E : Tariff z.k}

theorem Modest.nn (h : 0 ≤ D) (b : S.r.Mod (S.amount D)) : S.Modest D :=
  ⟨b,by rwa [posD_eq h]⟩

theorem modest_zero (S : Stage z) : S.Modest 0 := .nn le_rfl (by rw [amount_zero]; trop)

theorem Modest.neg (d : S.Modest D) : S.Modest (-D) := by
  rcases d with ⟨p,q⟩
  exact ⟨by rw [amount_neg]; trop -triggers, by rw [posD_neg,amount_sub]; trop -triggers⟩

theorem Modest.add (d : S.Modest D) (e : S.Modest E) : S.Modest (D+E) := by
  have h := S.amount_mono (posD_le (add_le_add D.le_posD E.le_posD) (add_nonneg D.posD_nn E.posD_nn))
  rw [S.amount_add] at h
  exact ⟨by rw [S.amount_add]; trop -triggers only [d.amount,e.amount],
    by trop -triggers only [h,d.pos,e.pos,S.amount_nn (D+E).posD_nn]⟩

theorem Modest.sub (d : S.Modest D) (e : S.Modest E) : S.Modest (D-E) := by
  rw [sub_eq_add_neg]; exact d.add e.neg

theorem Modest.arch {t} (p : S.r.Mod (t / S.N)) : S.Modest (arch t) := by
  rcases le_total 0 t with h|h
  · exact .nn (arch_nn h) (by rwa [amount_arch])
  · rw [← neg_neg (Tariff.arch t)]
    apply Modest.neg
    rw [← arch_neg]
    exact .nn (arch_nn (neg_nonneg.mpr h)) (by rw [amount_arch,neg_div]; trop -triggers)

theorem Modest.band (d : S.Modest D) : S.k.f.Mod (S.band D) := by
  trop only [d.amount,S.amount_eq D]

/-- Allowance for a positive, tiny error. -/
structure Spare (S : Stage z) (R : Tariff z.k) : Prop where
  nn : 0 ≤ R
  tiny : S.amount R ≺ₐ[S.r.v] 1

theorem Spare.modest (d : S.Spare D) : S.Modest D :=
  .nn d.nn (by trop -triggers only [d.tiny])

theorem Spare.add (d : S.Spare D) (e : S.Spare E) : S.Spare (D+E) :=
  ⟨add_nonneg d.nn e.nn, by rw [amount_add]; trop -triggers only [d.tiny,e.tiny]⟩

theorem spare_hurdle (S : Stage z) : S.Spare (arch (hurdle z.k)) :=
  ⟨arch_nn (hurdle_bounds z).1, by rw [amount_arch]; exact S.hurdle_tiny⟩

theorem spare_zero (S : Stage z) : S.Spare 0 := ⟨le_rfl, by rw [amount_zero]; trop⟩

/-- Room for a planar scalar move. -/
def Lite (S : Stage z) (a : z.k.K) := S.r.Mod (logHt a / S.N)

theorem Modest.lite (d : S.Modest D) {a} (h : D.Cost a) : S.Lite a := by
  have u : logHt a / S.N ≤ S.amount D.posD :=
    div_le_div_of_nonneg_right h.ht S.N_pos.le
  unfold Lite
  trop -triggers only [u,d.pos,logHt_nn a,S.N_pos]

theorem Lite.inv {a} (a₀ : S.Lite a) : S.Lite a⁻¹ := by
  unfold Lite; rw [logHt_inv]; exact a₀

theorem Lite.principal {a} (a₀ : S.Lite a) : S.Modest (prin a) := by
  have h : (prin a).posD.deg = logHt a := by standardize; exact (Divisor.ht_eq a).symm
  exact ⟨by simp [amount]; trop, by unfold amount; rw [h]; exact a₀⟩

theorem Lite.mul {a b} (a₀ : S.Lite a) (b₀ : S.Lite b) : S.Lite (a*b) :=
  (a₀.principal.add b₀.principal).lite ((cost_prin a).mul (cost_prin b))

theorem lite_one (S : Stage z) : S.Lite 1 := by unfold Lite; rw [logHt_one]; trop

variable [PlaceAPI]

theorem scalar_price (a : z.k.K) :
    z.price (z.scalar a) ≤ (logHt a + hurdle z.k) / z.n := by
  have h : (prin a).posD.deg = logHt a := by standardize; exact (Divisor.ht_eq a).symm
  rw [← h]
  exact ((Ship.scalar (cost_prin a)).mono (prin a).le_posD).price (prin a).posD_nn

theorem Modest.price (d : S.Modest D) {M} (h : Ship D M) : S.k.f.Mod (z.price M) := by
  have v := (h.mono D.le_posD).price D.posD_nn
  rw [add_div] at v
  change z.price M ≤ S.band D.posD + hurdle z.k / z.n at v
  trop only [v,d.pos,S.amount_eq D.posD,hurdle_bounds z]

theorem Modest.cheap (d : S.Modest D) {M} (h : Ship D M) : z.Cheap M := by
  trop only [d.price h]

theorem Lite.price {a} (a₀ : S.Lite a) : S.k.f.Mod (z.price (z.scalar a)) :=
  a₀.principal.price (Ship.scalar (cost_prin a))

theorem Lite.cheap {a} (a₀ : S.Lite a) : z.Cheap (z.scalar a) :=
  a₀.principal.cheap (Ship.scalar (cost_prin a))

/-- Clear a matrix whose shipment fits a width budget plus errors. -/
theorem arc_ship [SQ.Passage]
    {x y : ℝˢ} {M} (hx : z.u.Mod x) (hy : z.u.Mod y)
    {t : ℝˢ} (e : S.u * (x + t/z.n - y) ≤ₐ[S.r.v] 0)
    (cheap : z.Cheap M) (d : S.Spare D) (h : Ship (arch t + D) M) :
    (S.arc x).Flow (S.arc y) (z.ver S.s M) := by
  by_cases m : M = 0
  · rw [m,z.ver_zero S.live]
    exact S.D.book.zero _ _
  let r := D.deg + hurdle z.k
  obtain ⟨b,n,p⟩ := small (arch r - D) (by simp [r])
  obtain ⟨w,home,r0⟩ := cost_arch.mp (p.mono (sub_le_self _ d.nn))
  have deg : 0 ≤ t+r := by
    have h₀ := (h m).1; simp only [deg_add,deg_arch] at h₀
    dsimp [r]
    rw [← add_assoc]
    exact add_nonneg h₀ (hurdle_bounds z).1
  obtain ⟨ok,bound⟩ := (h m).2 (t+r) b deg
    (by rw [arch_add,add_sub_add_left_eq_sub]; exact p)
  have tiny : S.u * (r/z.n) ≺ₐ[S.r.v] 1 := by
    rw [S.price_ratio, add_div]
    change S.amount D + _ ≺ₐ[S.r.v] 1
    trop -triggers only [d.tiny,S.hurdle_tiny]
  refine S.clear_ver hx hy cheap n (z.ok_scalar w) ?_ ok ?_
  · rw [z.ht_scalar_eq]
    have k := div_le_div_of_nonneg_right (home (r0 n)) (by trop : (0:ℝˢ) ≤ z.n)
    have l := mul_le_mul_of_nonneg_left k S.unit.1.le
    trop -triggers only [l,tiny]
  · rw [add_div] at bound
    xtrop -triggers only [e,tiny,mul_le_mul_of_nonneg_left bound S.unit.1.le]

end Stage
end OAI.NumberTheory.RankCircuits.MW
