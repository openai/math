module
public import OAI.NumberTheory.RankCircuits.Crystal.Rime
public import OAI.NumberTheory.RankCircuits.Crystal.Bottle
public import OAI.NumberTheory.RankCircuits.Spectral.Blue
public import OAI.NumberTheory.RankCircuits.EC.Flame

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Deck
local notation "G" => Grid J.d

open Brew Spectral
open scoped SumMist

lemma tight_iff (x : J.K) : r.p.Tight 0 (J.incl x) ↔ ‖r.emb x‖ = 1 := by
  rw [r.p.teq,← J.fin_incl r.emb]; rfl

lemma basic_tight (s t) : r.p.Tight 0 (J.incl ((basic J s).read t)) :=
  r.p.teq.mpr ((basic_blue J s t).unit r.clean (J.fin r.emb))

lemma fresh_psi {a} (h : Fresh J a) (ha : IsOfFinAddOrder (pr a))
    {x} (hx : pr x ∈ grid J.d) : r.p.Tight 0 (E.T.psi a x) :=
  r.psi ((grid _).add_mem (gridL (J:=J) ⟨_,hx⟩) (E.grid_of_level h.1 ha))
    (fun e => h.2 (by rw [← neg_eq_of_add_eq_zero_right e]; exact J.main.neg_mem (grid_main hx)))

lemma basic_den (s) {x} (hx : pr x ∈ grid J.d) :
    r.p.Tight 0 ((basic J s).den x) := by
  apply (r.fresh_psi (basicWeft J s).ha _ hx).mul₀ (r.fresh_psi (basicWeft J s).hb _ hx)
  all_goals
    cases s <;>
      simp only [basicWeft, primary, Weft.neg, map_zsmul, map_neg, pr_up] <;>
      first | exact J.b_tors.zsmul | exact J.b_tors.zsmul.neg

lemma tile_basic (s) (w : G) :
    r.page.Tile 2 (fun t => J.incl ((basic J s).read (t+w))) := by
  refine ⟨fun t => (r.basic_tight _ _).down,
    _,_,_,(basic J s).den_sec.translate w.val.up,(basic J s).num_sec.translate w.val.up,
    fun t x hx => ?_⟩
  have e : pr (x+w.val.up) = (t+w).val := by simp [hx]
  have u := r.basic_den s (by rw [e]; exact (t+w).property)
  refine ⟨u.mul₀ (r.p.teq.mpr (r.w.v_phase ..)), ?_⟩
  rw [←(basic J s).eval _ _ e,mul_right_comm ((basic J s).den _),mul_div_cancel₀ _ u.ne]

namespace Winter
variable {r} (w : Winter r) {U n : ℕ}

theorem probe (span : r.Span U) (hn : 16*n ≤ U^2)
    {α β : w.b.Order} (ha : w.b.size α ≤ U) (hb : w.b.size β ≤ U)
    (s) (a : G) (c l m : ℕ) (bal : l*m=c*c)
    (h₁ : (l^2+c^2)*2+2 < J.d^2)
    (h₂ : (m^2+c^2)*2+2 < J.d^2) :
    Prepared r 0 n
      (((l^2+c^2)*2+2) * w.b.size α + U^100)
      (((m^2+c^2)*2+2) * w.b.size β + U^100)
      (fun t => (basic J s).read (c • (w.action α t.1 + w.action β t.2) + a)) := by
  refine ⟨fun t => (r.tight_iff _).mp (r.basic_tight ..),?_⟩
  have e : -(l:ℤ)*m+c*c=0 := by rw [neg_mul,←Int.natCast_mul,bal]; simp
  simp only [zero_add,pow_zero,one_mul,smul_add]
  simpa [Function.comp_def,Sheet.combine] using
    ((w.effect span hn ha).probe (r:=(c:ℤ)) (m:=(c:ℤ)) (l:=2)
      (w.effect span hn hb) (r.tile_basic s a) (-l) m e
      (by push_cast; rw [neg_sq]) (by push_cast; exact le_rfl) h₁ h₂)

lemma drop_repr [PlaceAPI] (a : G) :
    ∃ c : ℂ, r.p.B 0 c ∧ ∀ t, r.page.bead (r.pin.shift a) t + c =
      r.s * J.incl (J.drop (t+a)) := by
  refine ⟨r.s * J.incl J.float,?_,?_⟩
  · apply (r.p.ts.down.mono (by decide : (0:ℤ) ≤ 1)).lmul
    rw [r.p.ble]
    exact (J.clear_float r.w).trans (by simp [Rain.w,Base.allow,E.relief_fin,r.clean])
  · intro t; rw [J.incl_drop, mul_add]
    simp [Sheet.bead,η,pin,add_assoc]

theorem tilt [PlaceAPI] (span : r.Span U)
    {α β : w.b.Order} (ha : w.b.size α ≤ U) (hb : w.b.size β ≤ U)
    (a : G) (j : ℕ) (hj : j+16*n ≤ U^2) :
    Prepared r j n (U^110) (U^110)
      (fun t => J.drop (w.action α t.1 + w.action β t.2 + a)^j) := by
  obtain ⟨c,b,e⟩ := drop_repr (r:=r) a
  refine ⟨fun t => by rw [map_pow,norm_pow,J.drop_test _ r.test _, one_pow], ?_⟩
  have h := (w.effect span hj ha).bead (w.effect span hj hb)
    (by change 5 < J.d^2; spade [span]) (r.pin.shift a)
  refine (((h.add (fr_c b)).pow j).inflate ?_).congr fun t => ?_
  · rw [add_zero]; constructor <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    all_goals spade [span,ha,hb,hj]
  · simp only [map_pow,Pi.pow_apply,Pi.add_apply,e,mul_pow]

end Winter

/-- Twist over K. -/
def Tinge (d : ℕ) (y : Pt) (f : G → J.K) := r.Wrap d y (J.incl ∘ f)

lemma tinge_gate {c : ℕ} {y : Z} (hy : pr y ∈ E.level J.d) (hc : c ∣ J.d) :
    r.Tinge (c^2) (pr y) (J.gate c y) := by
  have hy := local_main hy
  let z := (J.d/c) • y
  have hz : pr z ∈ J.full := by rw [map_nsmul]; exact J.full.nsmul_mem (J.main_full hy) _
  have cz : c • z = J.d • y := by rw [←mul_smul,Nat.mul_div_cancel' hc]
  refine ⟨fun t => (r.tight_iff _).mpr ((J.gate_stamp c hy t).unit r.test _),
    y, _, _, _, rfl, ((E.T.sec_psi (-J.b.up)).pull c).adjust (by simp) rfl,
    ((E.T.sec_psi (z-J.b.up)).pull c).adjust (by simp)
      (by rw [smul_sub, natCast_zsmul, cz, smul_neg]; rfl),
    fun t x hx => ?_⟩
  have e : pr (c • x) = c • t.val := by simp [hx]
  have g : pr (c • x) ∈ grid J.fullN := e.symm ▸ (grid _).nsmul_mem (gridL t) _
  have u : r.p.Tight 0 (E.T.psi (-J.b.up) (c • x)) := by
    apply r.psi <;> rw [map_neg,pr_up]
    · exact (grid _).add_mem g ((grid _).neg_mem J.b_full_grid)
    · rw [e,Ne,add_neg_eq_zero]
      exact fun k => J.b_not_main (k ▸ J.main.nsmul_mem (J.grid_main t) _)
  rw [natCast_zsmul]
  refine ⟨u,?_⟩
  rw [Function.comp_apply,Job.gate,←e,J.lamp_pr,J.incl_candle hz (E.grid_level _ g),
    mul_div_cancel₀ _ u.ne]

variable {r}

lemma Tinge.drift {y d f} (h : r.Tinge d y f) (c : G) :
    r.Tinge d (y+c.val) (fun t => f t * J.bow t c) := by
  simpa [Tinge,Function.comp_def,Job.incl_bow] using Wrap.mul h (Wrap.wrap_chi r c)

lemma tinge_one (r : Rain J) : r.Tinge 0 0 (fun _ => 1) := by
  unfold Tinge; simp only [Function.comp_def,map_one]
  exact Wrap.const r.p.t1

lemma Tinge.tight {d y f} (h : r.Tinge d y f) (t) : ‖r.emb (f t)‖ = 1 :=
  (r.tight_iff _).mp (Wrap.unit h t)

theorem Winter.pair (w : Winter r) {m k : ℤ} {i j d e l h f g y U n}
    (hy : y ∈ E.level J.d) (s : r.Span U) (hn : 16*n ≤ U)
    (hh : r.Tinge d y h) (hf : r.Tinge e (m • y) f) (hg : r.Tinge l (k • w.F y) g)
    (ilo : 2*m^2*d+e+2 ≤ (i:ℕ)) (jlo : 2*k^2*d+1+2 ≤ (j:ℕ))
    (hi : i < J.d^2) (hj : j < J.d^2) :
    Prepared r (384*n) n i (j*r.q.val+l+U^110)
      (fun t => h (m • t.1 + k • w.bar t.2) / (f t.1 * g t.2)) := by
  refine ⟨fun t => by simp [hh.tight,hf.tight,hg.tight],?_⟩
  rw [show 384*n = 24*(16*n) by omega]
  simp only [map_div₀,map_mul]
  unfold Tinge at hh hf hg
  have p := w.join hy s hn hh hf hg ilo jlo hi hj
  exact p

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
