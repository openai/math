module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KSpanCost
public import OAI.NumberTheory.Transcendence.Exponential.RR.KSplitter
import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberField
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap
public import OAI.NumberTheory.Transcendence.Exponential.RR.KMask
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

/-!
# Fields of sheets
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open Polynomial Filter Real Module
open Arith Local NumberField

variable {k : Type} [Field k] [NumberField k] [Algebra k qbar]

local notation "ι" => algebraMap k qbar

lemma unramified_iff (p : ℕ) [Fact p.Prime] :
    ¬ (p : ℤ) ∣ discr k ↔ ∀ v : qbar →+* Qpbar p, ∀ g ∈ Local.inertia p, ∀ x,
      resQ v g (ι x) = ι x := by
  let f := qbar.val.comp (ι).toRatAlgHom
  let K := f.fieldRange
  let e : k ≃ₐ[ℚ] K := AlgEquiv.ofInjectiveField f
  have : FiniteDimensional ℚ K := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have : NumberField K := {}
  rw [discr_eq_discr_of_algEquiv k e, not_dvd_discr_iff]
  refine ⟨fun h v g hg x =>
    (mem_GK K).mp ((mem_localGal K v).mp (h v hg)) _ ⟨x,rfl⟩,
    fun h v g hg => (mem_localGal K v).mpr ((mem_GK K).mpr fun x hx => ?_)⟩
  obtain ⟨y,hy⟩ := hx
  rw [← show ι y = x from Subtype.ext hy]
  exact h v g hg y

public lemma padic_nat {p n : ℕ} [Fact p.Prime] (Ω : Type) [NormedField Ω]
    [NormedAlgebra ℚ_[p] Ω] (h : ¬ p ∣ n) : ‖(n : Ω)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] Ω), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr h

lemma ev_not_dvd {d : ℕ} (hd : 0 < d) : ∀ᶠ p : Nat.Primes in cofinite, ¬ p.val ∣ d :=
  ((Set.finite_Iic d).preimage Subtype.val_injective.injOn).subset
    fun _ hp => Nat.le_of_dvd hd (not_not.mp hp)

lemma ev_le (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : qbar →+* Qpbar p, ‖v x‖ ≤ 1 := by
  obtain ⟨d,hd,-,h⟩ := exists_nat_denom_single x
  refine (ev_not_dvd hd).mono fun p hp v => ?_
  have : ‖v (d * x)‖ ≤ 1 :=
    abv_le_one_of_isIntegral (w := Gauss.pullAbs v) Gauss.nonarch_pullAbs h
  rwa [map_mul,map_natCast,norm_mul,padic_nat _ hp,one_mul] at this

lemma ev_eq {x : qbar} (hx : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : qbar →+* Qpbar p, ‖v x‖ = 1 := by
  filter_upwards [ev_le x,ev_le x⁻¹] with p hp hp' v
  have := mul_le_of_le_one_right (norm_nonneg (v x)) (hp' v)
  rw [← norm_mul,← map_mul,mul_inv_cancel₀ hx,map_one,norm_one] at this
  exact (hp v).antisymm this

lemma ev_good (M : Line qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : qbar →+* Qpbar p, Good M v := by
  filter_upwards [(finite_setOfPred_isRoot M.ne).eventually_all.mpr fun y _ =>
      ev_eq (x := (taylor y M.d).trailingCoeff) (by simpa [taylor_eq_zero] using M.ne),
    M.d.support.finite_toSet.eventually_all.mpr fun n _ => ev_le (M.d.coeff n),
    ev_eq (leadingCoeff_ne_zero.mpr M.ne)] with p trail coeff lead v
  refine ⟨fun n => ?_, lead v, fun y hy => trail y hy v⟩
  by_cases h : M.d.coeff n = 0
  · simp [h]
  · exact coeff n (mem_support_iff.mpr h) v

variable {L : Line k} {a b : k} {Y T : Cover L}

omit [NumberField k] in
lemma ev_ord (ha : L.d.eval a ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : qbar →+* Qpbar p, Ordinary (L.map ι) v (ι a) := by
  have ne : (L.map ι).d.eval (ι a) ≠ 0 := by
    change (L.d.map ι).eval _ ≠ 0
    rwa [eval_map, eval₂_at_apply, map_ne_zero_iff _ (ι).injective]
  filter_upwards [ev_le (ι a), ev_eq ne] with p hp hp' v
  exact ⟨hp v,hp' v⟩

omit [NumberField k] in
public lemma Closure.budget (h : Closure Y T) :
    (Y.tensor qbar).SplittingBudget T.deg := by
  let u := T.tensorChange qbar
  rw [← u.deg]
  exact (h.split.change (Y.tensorChange qbar) u).budget (h.regular.change u)

variable [Cover.SpectralKit] [Cover.LiftKit]

omit [NumberField k] in
lemma fixed_sheet (h : Closure Y T) (hc : Cohesive (Y.tensor qbar))
    {p : ℕ} [Fact p.Prime] (v : qbar →+* Qpbar p)
    (hp : ¬ p ∣ T.deg) (hl : Good (L.map ι) v)
    (ha : Ordinary (L.map ι) v (ι a)) (r : Y.Fiber (.id k) a)
    (hb : Ordinary (L.map ι) v (ι b))
    {g} (hg : g ∈ Local.inertia p) (fix : ∀ x, resQ v g (ι x) = ι x)
    (q : Sheets Y b) (x : Y) : resQ v g (q.val x) = q.val x := by
  let σ := (resQ v g).toRingHom
  have hi (y) : v (σ y) = g (v y) := resQ_apply ..
  let u := Y.tensorChange qbar
  let c := u.ofFactor u σ (DFunLike.ext _ _ fix)
  have cc y : c (u y) = u y := Cover.Change.ofFactor_apply ..
  obtain ⟨s,he⟩ := (u.fiber (.id qbar) _).surjective
    ⟨Sol.map r.val ι,congrArg ι r.property⟩
  have hs y : s.val (u y) = ι (r.val y) := DFunLike.congr_fun (congrArg Subtype.val he) y
  have hp' : ∀ y, s.val (c y) = σ (s.val y) := by
    obtain ⟨e,he',-⟩ := change_action (.id qbar) (ι a) c σ (fix _) (fun _ => rfl)
    have hfix : e s = s := by
      refine (u.fiber (.id qbar) _).injective (Subtype.ext (Sol.ext fun y => ?_))
      change (e s).val (u y) = s.val (u y)
      calc
        _ = (e s).val (c (u y)) := by rw [cc]
        _ = _ := by rw [he',hs]; exact fix _
    intro y
    simpa only [hfix] using he' s y
  obtain ⟨e,he',-⟩ := change_action (.id qbar) (ι b) c σ (fix _) (fun _ => rfl)
  obtain ⟨t,ht⟩ := (u.fiber (.id qbar) (ι b)).surjective q
  have eq := inertia hl
    ⟨_,h.budget,by rw [map_natCast]; exact padic_nat _ hp⟩ hc σ c
    (fun y => by rw [hi,norm_gqp_apply])
    (fun y hy => by rw [map_sub,hi]; exact mem_inertia_iff_norm.mp hg _ hy)
    ha s hp' hb t (e t) (he' t)
  have val : t.val (u x) = q.val x := DFunLike.congr_fun (congrArg Subtype.val ht) x
  change σ (q.val x) = _
  simpa only [← eq,cc,val] using (he' t (u x)).symm

@[expose] public def Samples (Y : Cover L) (a b : k) (F : IntermediateField k qbar) : Prop :=
  ∀ c ∈ ({a,b} : Set k), ∀ q : Sheets Y c, ∀ x, q.val x ∈ F

omit [NumberField k] [Cover.SpectralKit] [Cover.LiftKit] in
lemma samples_closure (h : Closure Y T) (pos : 0 < Y.deg)
    {F} (hF : Samples Y a b F) : Samples T a b F := by
  intro c hc q x
  have mem (f : Y →ₐ[L.R] T) y : q.val (f y) ∈ F := hF c hc (Cover.pullFiber f q) y
  have hx := h.gen.ge (show x ∈ (⊤ : Subalgebra L.R T) from trivial)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f,y,rfl⟩ := Set.mem_iUnion.mp hx
    exact mem f y
  | algebraMap r =>
    obtain ⟨f,-⟩ := h.split
    rw [← (f ⟨0,pos⟩).commutes]
    exact mem _ _
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact F.add_mem hx hy
  | mul _ _ _ _ hx hy =>
    rw [map_mul]
    exact F.mul_mem hx hy

omit [Cover.SpectralKit] [Cover.LiftKit] in
lemma avoid {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∃ M : ℕ, 0 < M ∧ ∀ p, ¬ p.val ∣ M → P p :=
  ⟨∏ p ∈ (eventually_cofinite.mp h).toFinset, p.val,
    Finset.prod_pos (fun p _ => p.prop.pos),
    fun p hp => by_contra fun ne => hp (Finset.dvd_prod_of_mem _ (by simpa))⟩

omit [Cover.SpectralKit] [Cover.LiftKit] in
lemma all_fieldBound (F : IntermediateField k qbar) [NumberField F]
    {M : ℕ} (pos : 0 < M) {B : ℝ} (hB : 1 ≤ B)
    (hd : log (finrank ℚ F) ≤ B) (hm : log M ≤ B)
    (h : ∀ p : Nat.Primes, ¬ p.val ∣ M → ∀ v : qbar →+* Qpbar p, ∀ g ∈ Local.inertia p,
      ∀ x ∈ F, resQ v g x = x) :
    ∀ E ≤ F.toSubfield, FieldBound E (3 * B^2) := by
  intro E hE
  let f : E →ₐ[ℚ] F := (Subfield.inclusion hE).toRatAlgHom
  have : FiniteDimensional ℚ E := .of_injective f.toLinearMap f.injective
  have : NumberField E := {}
  have he : log (finrank ℚ E) ≤ B := le_trans
    (log_le_log (by exact_mod_cast finrank_pos)
      (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f := f.toLinearMap) f.injective))) hd
  refine ⟨inferInstance,by nlinarith,?_⟩
  have r : log (rootDiscr E) ≤ (2 * log (finrank ℚ E) + 1) * log M := by
    refine root_bound pos (fun p hp => ?_)
    by_contra ne
    exact (unramified_iff (k := E) p.val).mpr (fun v g hg x => h p ne v g hg x (hE x.property)) hp
  refine r.trans ((mul_le_mul (show 2*log (finrank ℚ E) + 1 ≤ 3 * B by linarith)
    hm (log_nonneg (by exact_mod_cast pos)) (by positivity)).trans ?_)
  rw [mul_assoc,sq]

public theorem fields (ha : L.d.eval a ≠ 0) (hb : L.d.eval b ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Y T : Cover L}, Closure Y T → 0 < Y.deg →
      Cohesive (Y.tensor qbar) →
      (Nonempty (Y.Fiber (.id k) a) ∨ Nonempty (Y.Fiber (.id k) b)) →
      ∃ F : IntermediateField k qbar, Samples Y a b F ∧ Samples T a b F ∧
        ∀ E ≤ F.toSubfield, FieldBound E (3 * (C + 2 * log T.deg)^2) := by
  obtain ⟨M,pos,hM⟩ := avoid ((ev_good (L.map ι)).and
    ((ev_ord ha).and ((ev_ord hb).and
      (ev_not_dvd (Int.natAbs_pos.mpr (discr_ne_zero k))))))
  have kd := finrank_pos (R := ℚ) (M := k)
  have kl := log_nonneg (x := finrank ℚ k) (by exact_mod_cast kd)
  have ml := log_nonneg (x := M) (by exact_mod_cast pos)
  refine ⟨1 + log M + log (finrank ℚ k), by linarith, ?_⟩
  intro Y T h hd hc hr
  let F := Y.fiberField (.id k) a qbar ⊔ Y.fiberField (.id k) b qbar
  have : NumberField F := NumberField.of_module_finite k F
  have hF : Samples Y a b F := by
    rintro c (rfl|rfl)
    · exact (Y.fiberField_le_iff (.id k) c qbar F).mp le_sup_left
    · exact (Y.fiberField_le_iff (.id k) c qbar F).mp le_sup_right
  have tl := log_nonneg (x := T.deg) (by exact_mod_cast h.pos)
  have td : 0 < (T.deg : ℝ) := by exact_mod_cast h.pos
  refine ⟨F,hF,samples_closure h hd hF,all_fieldBound F (Nat.mul_pos pos h.pos) (by linarith)
    ?_ ?_ ?_⟩
  · have d c (h' : L.d.eval c ≠ 0) :=
      Nat.le_of_dvd h.pos (h.split.finrank_fiberField_dvd (.id k) c qbar h.regular h')
    have fld : finrank k F ≤ T.deg * T.deg := (IntermediateField.finrank_sup_le ..).trans
      (Nat.mul_le_mul (d a ha) (d b hb))
    have l := log_le_log (by exact_mod_cast finrank_pos)
      (Nat.cast_le (α := ℝ) |>.mpr fld)
    rw [Nat.cast_mul,log_mul td.ne' td.ne'] at l
    rw [← finrank_mul_finrank ℚ k F,Nat.cast_mul,log_mul]
    · linarith only [l,ml]
    all_goals exact_mod_cast finrank_pos.ne'
  · rw [Nat.cast_mul,log_mul (by positivity) td.ne']; linarith
  · intro p hp v g hg
    obtain ⟨hl,oa,ob,un⟩ := hM p (fun dvd => hp (dvd_mul_of_dvd_left dvd _))
    rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs] at un
    have fix := (unramified_iff (k := k) p).mp un v g hg
    let E : IntermediateField k qbar :=
      { ((resQ v g).toRingHom.eqLocusField (.id _)) with algebraMap_mem' := fix }
    have pT : ¬ p.val ∣ T.deg := fun dvd => hp (dvd_mul_of_dvd_right dvd _)
    obtain ⟨z,hz,⟨r⟩⟩ : ∃ z, Ordinary (L.map ι) v (ι z) ∧ Nonempty (Y.Fiber (.id k) z) :=
      hr.elim (fun h => ⟨_,oa v,h⟩) (fun h => ⟨_,ob v,h⟩)
    have sub c (ok : Ordinary (L.map ι) v (ι c)) : Y.fiberField (.id k) c qbar ≤ E :=
      (Y.fiberField_le_iff ..).mpr (fixed_sheet h hc v pT (hl v) hz r ok hg fix)
    have sub' : F ≤ E := sup_le (sub a (oa v)) (sub b (ob v))
    exact fun x hx => sub' hx

end OAI.NumberTheory.Transcendence.Exponential.RR.K
