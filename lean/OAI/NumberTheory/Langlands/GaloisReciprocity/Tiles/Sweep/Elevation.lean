module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Course
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Setting the clock and the high-slot mass
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Real Pack

lemma mass_pos (s : Finset Nat.Primes) : 0 < mass s ↔ s.Nonempty := by
  refine ⟨fun h => Finset.nonempty_iff_ne_empty.mpr ?_, fun h => Finset.sum_pos ?_ h⟩
  · rintro rfl; simp [mass] at h
  · intro p _
    change 0 < log p.val / p.val
    rw [← omega_shot .low]
    exact omega_pos _

private lemma leverage {T w : ℝ} (b : w ≤ 1/100)
    {P : Finset Nat.Primes} (s : P ⊆ band T (T+w)) (g : 0 < mass P) :
    T ≤ exp 1 * (exp T * mass P) := by
  obtain ⟨p,q⟩ := (mass_pos P).mp g
  have u : log p.val ∈ Set.Icc T (T+w) := mem_band.mp (s q)
  have pos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← mul_assoc, ← exp_add]
  have : (p.val : ℝ) ≤ exp (1+T) := by
    rw [← log_le_iff_le_exp pos]; linarith [u.2]
  have v : ∀ r : Nat.Primes, 0 < PNT.primes.L r / (r.val:ℝ) := fun r =>
    (omega_shot .low r) ▸ omega_pos (shot .low r)
  have h : log p.val / p.val ≤ mass P := Finset.single_le_sum (fun r _ => (v r).le) q
  rw [mul_comm]
  exact u.1.trans (((div_le_iff₀ pos).mp h).trans (mul_le_mul_of_nonneg_left this g.le))

variable [Scope]

private lemma shelf {s x y z w : HR} (h : Huge s) (hx : Subpower s x)
    (hy : Subpower s y) (hz : Subpower s z) (hw : Subpower s w) :
    ∃ (_ : Clock) (f : HR), PowerGap fuel s ∧ Huge f ∧ PowerGap fuel f ∧ PowerGap f s ∧
      Moderate base x ∧ Moderate rate y ∧ Moderate rate z ∧ Moderate rate w := by
  let k := s.log + |x| + |y| + |z| + |w|
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hz0 := abs_nonneg z
  have hw0 := abs_nonneg w
  have p := huge_log h
  have b : Huge k := p.mono (by unfold k; linarith)
  have g : PowerGap k s := (subpower_iff_powerGap h.not_limited).mp
    (((((gap_log h).subpower.add hx.abs).add hy.abs).add hz.abs).add hw.abs)
  obtain ⟨_,e,f⟩ := start_clock b h g
  obtain ⟨t,ht,ft,ts⟩ := between_gap flush h f
  have cheap {a : HR} (ha : |a| ≤ k) : Moderate base a :=
    e.symm ▸ moderate_self.of_abs_le (ha.trans (le_abs_self _))
  refine ⟨inferInstance,t,f,ht,ft,ts,cheap ?_,between.subpower.moderate.trans (cheap ?_),
    between.subpower.moderate.trans (cheap ?_), between.subpower.moderate.trans (cheap ?_)⟩
  all_goals unfold k; linarith [p.pos]

variable {K : Type} [NormedField K] {a : ∀ [Tick], Pad K}
  {T w : ∀ [Tick], ℝ} {single : Prop} {P : ∀ [Tick], Finset Nat.Primes}
  {extra : HR}

private lemma pickClock
    (h : Tested uf (fun i => @T ⟨i⟩) (fun i => @a ⟨i⟩))
    (r : Reach single uf (fun i => @T ⟨i⟩) (fun i => @w ⟨i⟩)
      (fun i => @a ⟨i⟩) (fun i => @P ⟨i⟩))
    (sz : Moderate (glim T) (glim w⁻¹))
    (m : Subpower (glim T).exp extra)
    (v : Often (w ≤ 1/100 ∧ P ⊆ band T (T+w) ∧ 0 < mass P)) :
    ∃ (_ : Clock) (f : HR), Huge f ∧ PowerGap fuel f ∧
      Moderate base (glim (fun [Tick] => (a.layers:ℝ))) ∧ Moderate rate (glim w⁻¹) ∧
      (¬ single → Moderate rate extra ∧ Moderate rate (glim T)) ∧
      PowerGap f (glim T).exp ∧
      PowerGap f (glim (exp T * mass P)) := by
  have g : Huge (glim T) := h.big
  rcases r with rich | ⟨s,width,c⟩
  · obtain ⟨_,f,-,hf,p,t,l,b,e,d⟩ :=
      shelf (huge_ex g) h.layer_count (gap_ex g).subpower m rich
    refine ⟨inferInstance,f,hf,p,l,b.trans sz,fun _ => ⟨e,b⟩,t, not_moderate.mp fun q => t.not_moderate ?_⟩
    change Moderate rate (glim (mass P)⁻¹) at d
    have d' := p.subpower.moderate.trans (credit.subpower.moderate.trans d)
    have eq : glim (exp T * mass P) * glim (mass P)⁻¹ = (glim T).exp := by
      pulse [v] with h; exact mul_inv_cancel_right₀ h.2.2.ne' _
    rw [← eq]; exact q.mul d'
  · obtain ⟨_,f,-,hf,p,t,l,-,-,-⟩ := shelf g c c c c
    refine ⟨inferInstance,f,hf,p,l,?_,fun n => (n s).elim,t.trans (gap_ex g), t.mono_right ?_⟩
    · have e : Often (w = 1/100) := width
      have : glim w⁻¹ = uf.std (1/(100:ℝ))⁻¹ := by pulse [e] with e; rw [e]
      rw [this]
      exact (limited_std _).moderate
    · refine ((limited_std (exp 1)).moderate.mul moderate_self).of_le g.pos.le ?_
      pulse [v] with h; exact leverage h.1 h.2.1 h.2.2

omit [Scope] in
private lemma narrow {w T : ℝ} (hw : w ≤ 1/100)
    {P : Finset Nat.Primes} (v : P ⊆ band T (T+w)) (hp : 0 < mass P)
    (F : ℝ) (hf : 1 ≤ F) :
    ∃ (Q : Finset Nat.Primes) (z : ℝ), Q ⊆ P ∧ z ∈ Set.Icc T (T+w) ∧
      0 < mass Q ∧ mass P ≤ 2 * F * mass Q ∧ ∀ p ∈ Q, |z - log p.val| ≤ F⁻¹ := by
  have hv (p) (h : p ∈ P) : log p.val ∈ Set.Icc T (T+w) := mem_band.mp (v h)
  let bin := fun p : Nat.Primes => ⌊(log p.val - T) * F⌋₊
  have ff : 0 < F := by linarith
  let s := Finset.range ⌈F⌉₊
  have side (p) (h : p ∈ P) : (bin p : ℝ) ≤ (log p.val - T) * F :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr (hv p h).1) ff.le)
  have hb (p) (h : p ∈ P) : bin p ∈ s := by
    have t : log p.val - T < 1 := by linarith [(hv p h).2]
    have : (bin p : ℝ) < F := (side p h).trans_lt (by nlinarith)
    exact Finset.mem_range.mpr (Nat.lt_ceil.mpr this)
  let Q := fun i => P.filter (fun p => bin p = i)
  have ne : s.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.ceil_pos.mpr ff)⟩
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image s (mass ∘ Q) ne
  have n : mass P ≤ (⌈F⌉₊ : ℝ) * mass (Q i) := calc
    _ = ∑ j ∈ s, mass (Q j) := (Finset.sum_fiberwise_of_maps_to hb _).symm
    _ ≤ ∑ _j ∈ s, mass (Q i) := Finset.sum_le_sum hi
    _ = _ := by simp [s]
  have pos : 0 < mass (Q i) :=
    pos_of_mul_pos_right (hp.trans_le n) (Nat.cast_nonneg _)
  obtain ⟨q,hq⟩ := (mass_pos _).mp pos
  obtain ⟨b,e⟩ := Finset.mem_filter.mp hq
  refine ⟨Q i,_,Finset.filter_subset ..,hv q b,pos,n.trans
    (mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one ff.le]) pos.le),?_⟩
  intro p h
  obtain ⟨a,g⟩ := Finset.mem_filter.mp h
  have top (r) : (log (r: Nat.Primes).val - T) * F < (bin r:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [← one_div, le_div_iff₀ ff, ← abs_of_pos ff, ← abs_mul, abs_le]
  have f₁ := top p
  have f₂ := top q
  have g₁ := side p a
  have g₂ := side q b
  rw [e] at f₂ g₂; rw [g] at f₁ g₁
  constructor <;> linarith

private lemma route [Clock] (t : Huge (glim T))
    (v : Often (0 < w ∧ w ≤ 1/100 ∧ P ⊆ band T (T+w) ∧ 0 < mass P))
    (sz : Moderate rate (glim w⁻¹))
    {F : ∀ [Tick], ℝ} (f : Huge (glim F)) (p : PowerGap fuel (glim F))
    (gt : PowerGap (glim F) (glim T).exp)
    (ge : PowerGap (glim F) (glim (exp T * mass P))) :
    ∃ m : ∀ [Tick], Map, Track T m ∧ Often (m.w = w ∧ m.station ⊆ P) := by
  have np : Negligible fuel (glim F)⁻¹ :=
    (negligible_inv f.pos.ne').mpr p.not_moderate
  have et : Negligible (glim F) ((glim T).exp)⁻¹ :=
    (negligible_inv (ex_pos _).ne').mpr gt.not_moderate
  have ep : 0 < glim (exp T * mass P) := by
    pulse [v] with h; exact mul_pos (exp_pos _) h.2.2.2
  have ee := (negligible_inv ep.ne').mpr ge.not_moderate
  have cheap : glim F ≤ (glim T).exp :=
    le_of_not_gt fun h => gt.not_moderate (moderate_self.of_le (ex_pos _).le h.le)
  obtain ⟨Q,h⟩ := Often.choose (show Often (∃ (Q : Finset Nat.Primes) (z : ℝ),
      Q ⊆ P ∧ z ∈ Set.Icc T (T+w) ∧ 0 < mass Q ∧ mass P ≤ 2*F*mass Q ∧
        ∀ r ∈ Q, |z - log r.val| ≤ F⁻¹) from by
    pulse [v,f.one_lt] with h g
    exact narrow h.2.1 h.2.2.1 h.2.2.2 F g.le)
  obtain ⟨z,a⟩ := Often.choose h
  let m : ∀ [Tick], Map := ⟨w,z,exp T/F,Q⟩
  refine ⟨m, ⟨t,?_,sz,?_,?_,?_,?_⟩, by pulse [a] with a; exact ⟨rfl,a.1⟩⟩
  · pulse [a,v,f.one_lt,cheap] with h g r s
    have : 0 < F := one_pos.trans r
    refine ⟨g.1,g.2.1,h.2.1,(one_le_div this).mpr s,
      div_le_self (exp_pos _).le r.le, h.1.trans g.2.2.1, h.2.2.1⟩
  · apply p.subpower.moderate.of_negligible
    have : glim m.mass⁻¹ = glim F * ((glim T).exp)⁻¹ := by
      pulse; simp [m,div_eq_mul_inv]
    rw [this]; exact moderate_self.mul_negligible et
  · have : glim (m.mass / exp T) = (glim F)⁻¹ := by
      pulse; dsimp [m]; field_simp
    rwa [this]
  · apply p.subpower.moderate.of_negligible
    refine ((((limited_std 2).moderate.mul moderate_self).mul moderate_self).mul_negligible ee).mono
      (leO_of_abs_le ?_)
    pulse [v,f.pos,a] with g r h
    have := g.2.2.2
    have := h.2.2.1
    dsimp [m]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
    exact h.2.2.2.1.trans_eq (by ring)
  · intro q hq
    apply credit.subpower.moderate.of_negligible
    refine np.mono (leO_of_abs_le ?_)
    pulse [a,hq] with h g
    exact (h.2.2.2.2 q g).trans (le_abs_self _)

lemma elevate {phase : PhaseBase K} {s : Seq K} {N : ℕ} [NeZero N]
    (h : Tested uf (fun i => @T ⟨i⟩) (fun i => @a ⟨i⟩))
    (g : Pack.Sweep single uf (fun i => @T ⟨i⟩) phase s N (fun i => @a ⟨i⟩))
    (e : Subpower (glim T).exp extra) :
    ∃ (_ : Clock) (m : ∀ [Tick], Map), Course T phase s N a m ∧
      PowerGap fuel (glim T).exp ∧
      (¬ single → Moderate rate extra ∧ Moderate rate (glim T)) := by
  obtain ⟨step,w₀,δ,P₀,sz,r,i,q⟩ := g
  let w : ∀ [Tick], ℝ := w₀ Tick.val
  let P : ∀ [Tick], Finset Nat.Primes := P₀ Tick.val
  have v : Often (0 < w ∧ w ≤ 1/100 ∧ P ⊆ band T (T+w) ∧ 0 < mass P) :=
    q.mono fun _ x => ⟨x.1,x.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1⟩
  obtain ⟨_,f,hf,p,l,b,ex,gt,ge⟩ :=
    pickClock (w:=w) (P:=P) (T:=T) (a:=a) h r sz e (by pulse [v] with g; exact g.2)
  obtain ⟨F,rfl⟩ : ∃ F : ∀ [Tick], ℝ, glim F = f := ⟨_,glim_grep f⟩
  obtain ⟨m,t,u⟩ := route h.big v b hf p gt ge
  refine ⟨inferInstance,m, ⟨t,h.valid,l,?_⟩, p.trans gt,ex⟩
  have close : Often (δ Tick.val ≤ (2 * (N:ℝ))⁻¹) := by
    have ip := i.mul_limited (limited_std (2 * (N:ℝ)))
    pulse [(ip.lt zero_le_one).le] with b
    rw [← one_div]
    have : 0 < N := NeZero.pos _
    exact (le_div_iff₀ (by positivity)).mpr b
  unfold Often at *
  filter_upwards [q,u,close] with i g f d
  let : Tick := ⟨i⟩
  intro k hk
  obtain ⟨θ,price,read,r⟩ := g.2.2.2.2.2.2 ⟨k,hk⟩
  refine ⟨θ,price, fun p hp => ⟨hk, read p (f.2 hp)⟩, ?_⟩
  intro l j ne
  obtain ⟨bad,fee,witness⟩ := r l j ne
  refine ⟨bad, fee.trans ?_, fun p hp h => ?_⟩
  · rw [f.1, div_eq_mul_inv, mul_comm _ (_⁻¹)]
    exact mul_le_mul_of_nonneg_right d g.1.le
  have eq : Map.turn k l.val j = if l < j then k else k+1 := by
    simp only [Map.turn, show l.val ≤ j.val ↔ l < j from by omega]
  rw [eq]
  apply witness p _ h
  rw [← g.2.2.1]
  simp only [Map.region,Map.center,Map.low,f.1] at hp
  exact hp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
