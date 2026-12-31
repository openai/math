module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Extend

/-!
# Unary operations

Tools for transporting additive implications through descent and
density; inclusion and spend.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

section
variable {X Y : AL} {P : Em B.geo X} {Q : Em B.geo Y}

lemma Sends.sees {v} (s : Sends P Q v) :
    Sees Q P.state v :=
  by_read P Q v s

lemma Sends.pull {v : X →+ Y} (s : Sends P Q v) (h : floorQ ≤ P) :
    pull Q X v ≤ P :=
  le_by fun m _ k => read_pull.mpr ⟨k.mono h,s m k⟩

omit [Basis B] in
lemma sees_limit {X : L} {p : State B.geo X} {v} {u w}
    (h : Tendsto u atTop (𝓝 p)) (k : Tendsto w atTop (𝓝 Q))
    (seq : ∀ n : ℕ, Sees (w n) (u n) v) :
    Sees Q p v := by
  refine sees_iff.mpr (le_antisymm ?_ (miss_nonneg ..))
  have t := ((tendsto_const_nhds (x := p)).dist h).const_mul 2 |>.add
    (((tendsto_const_nhds (x := Q)).dist k).const_mul 2)
  simp only [dist_self,mul_zero,add_zero] at t
  refine ge_of_tendsto' t fun n => (miss_le Q p (u n) v).trans (add_le_add le_rfl ?_)
  simpa only [(seq n).zero, add_zero] using miss_le_right Q (u n) (w n) v

lemma sends_limit (v : X →+ Y) {u w}
    (h : Tendsto u atTop (𝓝 P)) (k : Tendsto w atTop (𝓝 Q))
    (seq : ∀ n : ℕ, Sends (u n) (w n) v) :
    Sends P Q v := by
  refine fun _ _ t => t.comp v (sees_limit ?_ k (fun n => (seq n).sees))
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  exact h

end

namespace Hub
variable (H)

lemma descends (hf : ProperTent A k f) (hg : ProperTent A l g)
    (v : Stack p k A.s → Stack p l A.s)
    (s : ∀ R, 0 < R → ∀ᶠ D in big p, ∀ e : Edge A D,
      ∃ w, Sends (H.tape k R f D) (H.tape l R g D) w ∧
        ∀ x y, e.SRel x y → e.SRel (v x) (w y)) :
    Sends (H.showTent A k f) (H.showTent A l g) v := by
  obtain ⟨R,hr,i,j⟩ := ((eventually_gt_atTop 0).and ((H.hears hf).and (H.hears hg))).exists
  obtain ⟨_,e,a,b,c⟩ := ((ev_edge A).and (i.rises.and (j.falls.and (s R hr)))).exists
  obtain ⟨w,t,u⟩ := c e
  intro m x hx
  have sx := hx.mono i.sheet.floor
  obtain ⟨_,hy,h⟩ := Safe.lift sx e
  exact b e m (sx.anchor_post (pile p l A.s) v) (t m (a e m hx hy h)) (fun d => u _ _ (h d))

/-- An operation preserving all queries and commuting with bills. -/
def Natural (A : Node p) (R : ℝ) (v : Stack p k A.s →+ Stack p l A.s) : Prop :=
  (∀ i x, v (biller A k i x) = biller A l i (v x)) ∧
    ∀ f, Valid H A R f → Sends (H.query A k R f) (H.query A l R f) v

lemma tape_natural (k l : ℕ) (hr : 0 < R) (hf : Tent f) :
    ∀ᶠ D in big p, ∀ v, H.Natural D R v →
      Sends (H.tape k R f D) (H.tape l R f D) v := by
  obtain ⟨s,h⟩ := hf.encode p
  obtain ⟨t,a,b⟩ := (((H.good k hr hf).plays s h).and ((H.good l hr hf).plays s h)).exists
  filter_upwards [a,b,H.ev_uses hr (s.heat t)] with D i j u v hv
  rw [i,j]
  apply Sends.loosen
  apply u.sends
  intro r z m x hx
  simp only [Function.comp_apply,hv.1]
  exact u.speak z (hv.2 _ (u.valid r z) m hx)

variable [EmMetricTheorem]

lemma mul_const (hf : Cap A l f) (c : Stack p l A.s) :
    Sends (H.display A l f) (H.display A l f) (times c) := by
  obtain ⟨_,a,b,-⟩ := approx hf
  refine sends_limit (times c) (H.display_limit a b) (H.display_limit a b) fun n =>
    H.descends (b n) (b n) _ fun _ hr => ?_
  filter_upwards [H.tape_natural l l hr (b n).tent] with D h e
  obtain ⟨g,t⟩ := e.lift l
  exact ⟨_,h (times (g c)) ⟨fun _ _ => mul_left_comm ..,fun _ v _ _ k => v.stable k _⟩,
    fun _ _ k => (t c).mul k⟩

lemma incl (e : Edge A D) (h : D.n ≤ A.n) (r : A.s →+* D.s)
    (eq : ∀ x, D.s.embed (r x) = Ball.reduce p h (A.s.embed x))
    (hf : Cap A l f) :
    Pulls (H.display A l f) (H.display D l f) (Stack.map p l r).toAddMonoidHom := by
  have d := edge_cap e hf
  refine pulls_iff.mpr (Eq.symm (((H.profile d).pull_stable h r eq (cap_fit hf)).eq
    (H.profile hf) (Sends.pull ?_ (H.profile hf).floor)))
  obtain ⟨u,a,b,-⟩ := approx hf
  have k n : ProperTent D l (u n) := ⟨(b n).tent, edge_cap e (b n).cap⟩
  refine sends_limit _ (H.display_limit a b) (H.display_limit a k) fun n => ?_
  obtain ⟨_,i,j⟩ := ((H.hears (b n)).and (H.hears (k n))).exists
  intro m x hx
  refine i.edge j e m hx
    ((hx.mono i.sheet.floor).anchor_post (pile p l D.s) (Stack.map p l r)) ?_
  intro _ _
  change e.Rel _ ((Stack.map p l r _).coeff _)
  rw [Edge.Rel,Stack.coeff_map,eq,Ball.reduce_reduce,Ball.reduce_self]

lemma pay (hf : Cap A l f) {c d} (hc : Val A c d) :
    Pulls (H.display A l (fade (d*Real.log p) f)) (H.display A l f) (token l c) := by
  have n := mul_nonneg hc.nonneg (logp p).le
  refine pulls_iff.mpr (em_eq_of_rk (Sends.pull ?_ (H.profile (hf.fade n)).floor) ?_).symm
  · obtain ⟨_,a,b,-⟩ := approx hf
    refine sends_limit _ (H.display_limit (a.mk_le (fun j => (b j).cap.fade_le n)
      (a.ae.mono fun _ h => (h.sub_const _).max tendsto_const_nhds))
      (fun j => ⟨(b j).tent.fade n,(b j).cap.fade n⟩)) (H.display_limit a b) fun j => ?_
    refine H.descends ⟨(b j).tent.fade n,(b j).cap.fade n⟩ (b j) _ fun _ hr => ?_
    have hd := hc.nonneg
    obtain ⟨x,eq,hx⟩ := hc
    filter_upwards [H.tape_spend l hr (b j).tent hd,ev_mem x] with D h v e
    obtain ⟨u,k⟩ := v
    have r : e.Rel c u := by rw [Edge.Rel,← eq,← k,Ball.reduce_proj]
    have t : e.SRel (Stack.teich p l c) (Stack.teich p l u) := by
      rw [e.stack_iff,Stack.map_teich,Stack.map_teich,r]
      rfl
    exact ⟨_,h u ⟨x,k,hx⟩,fun _ _ => t.mul⟩
  rw [← sum_front,← sum_front (pull ..)]
  refine Finset.sum_le_sum fun i _ => rk_strictMono.monotone ?_
  have h := front_pull (H.display A l f) (token l c)
    (fun i => times (c ^ p^i.val))
    (fun _ _ _ k => k.transport (fun i a => c ^ p^i.val * a) (fun _ => mul_zero _)
      (Stack.coeff_teich_mul _ _)) i
  rw [(H.profile hf).grade,← pulls_iff.mp (H.pulls (cap_fit hf i) (hc.pow (p^i.val)))] at h
  rw [(H.profile (hf.fade n)).grade,scene,spread,slide_fade,Real.exp_neg,div_inv_eq_mul,
    Real.exp_nat_mul,Real.exp_log (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)),
    mul_comm,← mul_assoc,← Nat.cast_pow]
  exact h

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
