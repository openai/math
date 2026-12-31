module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Book
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ghost

/-!
# Export from meter logic

Finite-list implications, possibly with an all-hot premise on a set
of keys, have uniform displacement meaning on any finite board
containing those tests. We extend potential counterexamples to
arbitrarily large boards before taking a limit; the hot premise in
the limit follows by tracking leaf readings and using the rear rules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {B : Bank} {S : Set ℕ} {A : AL}

/-- Heat requirement on leaves in S. -/
def Lit (B : Bank) (S : Set ℕ) (b : Board) (h : ℝ) {X : L} (x : State B.geo X)
    (draw : X → Ω) : Prop :=
  ∀ i ∈ S, ∀ t A, ⟨A,Paid.leaf i t A⟩ ∈ b.items →
    Sees (Em.c B.geo A h) x ((Paid.leaf i t A).eval ∘ draw)

namespace Export

open Filter

section hot

variable [B.OK] [FiniteAPI B.geo] [TapAPI B] {m : Model B}

private lemma hot_pi {n : ℕ} {α : Fin n → Type} {f : Ω → ∀ i, α i}
    (h : ∀ i, m.Hot (fun ω => f ω i)) : m.Hot f := by
  induction n with
  | zero =>
    rw [show f = fun _ i => Fin.elim0 i from funext fun _ => funext fun i => Fin.elim0 i]
    exact fun _ => m.tap_const _ _
  | succ n ih =>
    have ht : m.Hot (fun ω => Fin.tail (f ω)) := ih (fun i => h i.succ)
    simpa only [Fin.cons_self_tail] using
      ((h 0).pair ht).map (fun p => Fin.cons (α := α) p.1 p.2)

private lemma hot_frag {n : ℕ} {α : Fin n → AL} {ps : ∀ i, Paid (α i)}
    (hp : ∀ i, m.Hot (ps i).eval) (s : Cut) (port : (∀ i, α i) → A) (ne) :
    m.Hot (Paid.frag s A ps port ne).eval := by
  let x := Paid.frag s A ps port ne
  let f := fun ω => port (fun i => (ps i).eval ω)
  have hf : m.Hot f :=
    (hot_pi (f := fun ω i => (ps i).eval ω) hp).map port
  have hc : Cyl x.eval := ReadsOnly.eval (mem_univ _)
  intro t
  apply Model.Read.tap (IsTap.const t)
  let h := max t 0
  have hh : 0 ≤ h := le_max_right ..
  have r := m.rear A x hh
  unfold x at r
  rw [Paid.rear] at r
  have h1 : m.Read (B.screen A (trim s)ᶜ h) x.eval :=
    ⟨hc, r _ List.mem_cons_self⟩
  have hd : m.Read (B.screen A (trim s) h) (fun ω => f ω - x.eval ω) :=
    ⟨hf.cyl.map₂ hc (· - ·), r _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have h2 : m.Read (B.screen A (trim s) h) x.eval := by
    have hf' := (hf h).read A id
    rw [Bank.shade_const] at hf'
    simpa only [id_eq, sub_sub_cancel] using
      (hf'.mono (B.screen_le_c A (measurable_trim s) hh)).sub hd
  have p := reg_patch (measurable_trim s).compl h
  have q := reg_patch (measurable_trim s) h
  refine (TapAPI.read_sup p q h1 h2).mono (B.shade_mono A (reg_const _) (p.sup q) ?_)
  exact .of_forall fun a => by
    by_cases ha : a ∈ trim s <;> simp [patch, ha, h]

private lemma hotOn
    (h : ∀ i ∈ S, ∀ t A, m.Hot (Paid.leaf i t A).eval) :
    m.HotOn S := by
  have hall {A} (x : Paid A) (hx : x.keys ⊆ S) : m.Hot x.eval := by
    induction x with
    | leaf =>
      rw [Paid.keys, singleton_subset_iff] at hx
      exact h _ hx _ _
    | frag _ _ _ _ _ ih =>
      rw [Paid.keys, iUnion_subset_iff] at hx
      exact hot_frag (fun i => ih i (hx i)) _ _ _
  intro X f hf
  have hi : used S ⊆ range Item.slot :=
    fun _ ⟨A,x,hx,_⟩ => ⟨⟨A,x⟩,hx⟩
  obtain ⟨_,ps,port,hp,hu⟩ := hf.present _ _ hi
  have he (i) : m.Hot (ps i).2.eval :=
    hall _ (Item.mem_used.mp (hu _ hf.dependsOn i))
  rw [← funext hp]
  exact (hot_pi (f := fun ω i => (ps i).2.eval ω) he).map port

end hot

section enlarge

variable {b c : Board} {h : ℝ}

private def Good (B : Bank) (S : Set ℕ) (b : Board) (h : ℝ) (x : Scene B.geo) : Prop :=
  Ready B b h x.x x.draw ∧ Lit B S b h x.x x.draw

private def Fixed (b : Board) {G : Geo finiteKit} (x y : Scene G) : Prop :=
  ∀ r : Test G, ReadsOnly b.slots r.f → y.error r = x.error r

private lemma add_good {p : Item} {hp} {x y : Scene B.geo}
    (hx : Good B S b h x) (hf : Fixed b x y) (low : LowAll y.x 0)
    (own : ∀ t ∈ p.2.rear B h, y.Has t)
    (leaf : ∀ i t A, (⟨A,Paid.leaf i t A⟩ : Item) = p →
      Sees (Em.c B.geo A h) y.x ((Paid.leaf i t A).eval ∘ y.draw)) :
    Good B S (b.add p hp) h y := by
  refine ⟨⟨hx.1.nonneg, low, ?_⟩, ?_⟩
  · rw [rear_add]
    rintro t (ht | ht)
    · exact own t ht
    · apply Scene.has_iff.mpr
      rw [hf t (rear_reads t ht)]
      exact Scene.has_iff.mp (hx.1.actual t ht)
  · rintro i hi t A (he | hm)
    · exact leaf i t A he
    · let r := test (Em.c B.geo A h) (Paid.leaf i t A).eval
      change y.Has r
      rw [Scene.has_iff, hf r (Board.eval_read hm)]
      exact Scene.has_iff.mp (hx.2 i hi t A hm)

variable [TapAPI B]

private lemma extend_one {x : Scene B.geo} (hx : Good B S b h x)
    (w : Paid A) (hn : ⟨A,w⟩ ∉ b.items) (hp : w.parents ⊆ b.items) :
    ∃ y, Good B S (b.add ⟨A,w⟩ hp) h y ∧ Fixed b x y := by
  classical
  let draw := fun (a : x.A) (z : A) => Function.update (x.draw a) w.slot z
  have eq (a : x.A) (z : A) (i) (hi : i ∈ b.slots) : draw a z i = x.draw a i :=
    Function.update_of_ne (by rintro rfl; exact hn (Board.mem_slots.mp hi)) _ _
  have ev (a : x.A) (z : A) : w.eval (draw a z) = z := Function.update_self ..
  cases w with
  | leaf i s A =>
    let y : Scene B.geo := { x with draw := fun a => draw a 0 }
    have f : Fixed b x y := by
      intro r hr
      have e : r.f ∘ y.draw = r.f ∘ x.draw := funext (fun a => hr.dependsOn (eq a 0))
      rw [Scene.error, e]
      rfl
    have e : (Paid.leaf i s A).eval ∘ y.draw = fun _ => 0 := funext (fun a => ev a 0)
    refine ⟨y,add_good hx f hx.1.low ?_ ?_,f⟩
    · dsimp
      rw [Paid.rear]
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      change Sees (B.screen A _ h) y.x ((Paid.leaf i s A).eval ∘ y.draw)
      rw [e]
      exact Sees.const ..
    · intro _ _ _ he
      cases he
      rw [e]
      exact Sees.const ..
  | frag s A ps port ne =>
    let g : Ω → A := fun ω => port (fun i => (ps i).eval ω)
    have rg : ReadsOnly b.slots g := Board.port_read hp
    obtain ⟨z,low,first,second,keep⟩ := TapAPI.insert (measurable_trim s) hx.1.nonneg
      hx.1.low A (g ∘ x.draw)
    let y : Scene B.geo := ⟨x.A.prod A, z, fun a => draw a.1 a.2, _, low⟩
    have f : Fixed b x y := by
      intro r hr
      have e : r.f ∘ y.draw = fun a => (r.f ∘ x.draw) a.1 :=
        funext (fun a => hr.dependsOn (eq a.1 a.2))
      rw [Scene.error, e]
      exact keep ..
    let v := (Paid.frag s A ps port ne).eval
    refine ⟨y,add_good hx f low ?_ ?_,f⟩
    · dsimp
      rw [Paid.rear]
      intro r hr
      rw [List.mem_cons,List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · have e : v ∘ y.draw = fun a => a.2 := funext (fun a => ev a.1 a.2)
        change Sees _ y.x (v ∘ y.draw)
        rw [e]
        exact first
      · have e : (fun ω => g ω - v ω) ∘ y.draw = fun a => g (x.draw a.1) - a.2 :=
          funext (fun a => congrArg₂ (· - ·) (rg.dependsOn (eq a.1 a.2)) (ev a.1 a.2))
        change Sees _ y.x ((fun ω => g ω - v ω) ∘ y.draw)
        rw [e]
        exact second
    · intro _ _ _ he; cases he

private lemma enlarge {x : Scene B.geo} (hx : Good B S b h x) (hc : b ≤ c) :
    ∃ y, Good B S c h y ∧ Fixed b x y := by
  induction hc using Board.induction_le with
  | refl => exact ⟨x,hx,fun _ _ => rfl⟩
  | step a ha p hp hq ih =>
    obtain ⟨y,hy,fy⟩ := ih
    obtain ⟨z,hz,fz⟩ := extend_one hy p.2 hp hq
    exact ⟨z,hz,fun r hr => (fz r (hr.extend (Board.slots_mono ha))).trans (fy r hr)⟩

end enlarge

section rear

variable [B.OK]

/-- Ready at all lower heights. -/
lemma ready_lower {b : Board} {X : L} {x : State B.geo X} {draw : X → Ω} {h k}
    (hx : Ready B b h x draw) (hk : 0 ≤ k) (hle : k ≤ h) : Ready B b k x draw := by
  refine ⟨hk, hx.low, ?_⟩
  rintro r ⟨⟨A,w⟩,hw,hr⟩
  have h0 : ∀ t ∈ w.rear B h, Sees t.r x (t.f ∘ draw) :=
    fun t ht => hx.actual t ⟨_,hw,ht⟩
  change r ∈ w.rear B k at hr
  cases w <;> rw [Paid.rear] at hr h0
  · obtain rfl := List.mem_singleton.mp hr
    exact (h0 _ List.mem_cons_self).mono (B.screen_mono _ (measurable_trim _).compl hle)
  · rw [List.mem_cons,List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (h0 _ List.mem_cons_self).mono (B.screen_mono _ (measurable_trim _).compl hle)
    · exact (h0 _ (List.mem_cons_of_mem _ List.mem_cons_self)).mono
        (B.screen_mono _ (measurable_trim _) hle)

end rear

open Topology

variable [B.OK] [FiniteAPI B.geo] [TapAPI B]

private lemma model_limit {ι : Type*} (U : Ultrafilter ι) (b : ι → Board) (h : ι → ℝ)
    (x : ι → Scene B.geo) (hx : ∀ i, Good B S (b i) (h i) (x i))
    (hb : Tendsto b U atTop) (hh : Tendsto h U atTop) :
    ∃ m : Model B, m.HotOn S ∧
      ∀ t : Test B.geo, Uses univ t.f → Tendsto (fun i => (x i).eval t) U (𝓝 (m.d t)) := by
  obtain ⟨d,hd,lim⟩ := Ghost.sound_closed.isCompact.ultrafilter_le_nhds
    (U.map (fun i => (x i).eval)) (by
      rw [le_principal_iff]
      exact show ∀ᶠ i in (U : Filter ι), Sound (x i).eval from
        .of_forall fun i => subset_closure (mem_range_self _))
  obtain ⟨e,he,sat,fr⟩ := Ghost.saturate Ghost.onePoint hd
  have conv (t : Test B.geo) (ht : Uses univ t.f) :
      Tendsto (fun i => (x i).eval t) U (𝓝 (e t)) := by
    rw [fr t ht]
    exact tendsto_pi_nhds.mp (show Tendsto (fun i => (x i).eval) U (𝓝 d) from lim) t
  have zero (t : Test B.geo) (ht : Uses univ t.f)
      (hs : ∀ᶠ i in (U : Filter ι), (x i).Has t) : e t = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (conv t ht) tendsto_const_nhds
      (hs.mono fun _ => Scene.eval_eq_zero.mpr)
  let m : Model B := {
    d := e
    sound := he
    sat := sat
    low := fun A f hf => zero _ hf (.of_forall fun i => sees_low (hx i).1.low _ _)
    rear := by
      intro A w k hk r hr
      obtain ⟨b0, hw⟩ := (Board.eventually_mem ⟨A,w⟩).exists
      have mem : r ∈ rear B b0 k := ⟨_,hw,hr⟩
      apply zero r ((rear_reads _ mem).extend b0.slots_used)
      filter_upwards [hb.eventually (eventually_ge_atTop b0), hh.eventually (eventually_ge_atTop k)]
        with i hb' hh'
      exact (ready_lower (hx i).1 hk hh').actual _ (rear_mono hb' mem)
  }
  refine ⟨m,hotOn ?_,conv⟩
  intro j hj t A r
  apply Model.Read.tap (IsTap.const _)
  rw [Bank.shade_const]
  have use : Uses univ (Paid.leaf j t A).eval :=
    ReadsOnly.eval ⟨_,_,rfl,subset_univ _⟩
  refine ⟨use.cyl,zero _ use ?_⟩
  filter_upwards [hb.eventually (Board.eventually_mem ⟨_,Paid.leaf j t A⟩),
    hh.eventually (eventually_ge_atTop r)] with i hi hr
  exact ((hx i).2 j hj t A hi).mono (Em.c_le_c _ _ hr)

/-- Uniform displacement export, with an all-hot premise on any set S. -/
lemma near_hot {b : Board} {Q R : Set (Test B.geo)}
    (hq : Supported b.slots Q) (hr : Supported b.slots R)
    (h : ∀ m, allTests B Q m → m.HotOn S → allTests B R m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ᶠ H in atTop, ∀ (X : AL) (x : State B.geo X.lab) (draw : X → Ω),
      Ready B b H x draw → Lit B S b H x draw → Near x draw Q η → Near x draw R ε := by
  by_contra bad
  simp only [eventually_atTop] at bad
  push Not at bad
  let small (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have pick (i : Board × ℕ) : ∃ H : ℝ, ∃ x : Scene B.geo,
      i.2 ≤ H ∧ Good B S (b ⊔ i.1) H x ∧ (∀ t ∈ Q, x.error t ≤ small i.2) ∧
        ¬ (∀ t ∈ R, x.error t ≤ ε) := by
    obtain ⟨H,hi,X,x,draw,rdy,lit,nq,nr⟩ := bad (small i.2) (by unfold small; positivity) i.2
    let y : Scene B.geo := ⟨X,x,draw,0,rdy.low⟩
    obtain ⟨z,hz,fz⟩ := enlarge (x := y) ⟨rdy,lit⟩ (le_sup_left (b := i.1))
    refine ⟨H,z,hi,hz,fun t ht => (fz t (hq.reads t ht)).trans_le (nq t ht),fun good => ?_⟩
    exact nr (fun t ht => (fz t (hr.reads t ht)).symm.trans_le (good t ht))
  choose H x hH hx nq nr using pick
  let F : Filter (Board × ℕ) := atTop ×ˢ atTop
  let U := Ultrafilter.of F
  have hf : Tendsto Prod.fst (U : Filter (Board × ℕ)) atTop :=
    tendsto_fst.mono_left (Ultrafilter.of_le F)
  have hs : Tendsto Prod.snd (U : Filter (Board × ℕ)) atTop :=
    tendsto_snd.mono_left (Ultrafilter.of_le F)
  obtain ⟨m,hm,conv⟩ := model_limit U _ H x hx (tendsto_atTop_mono (fun _ => le_sup_right) hf)
    (tendsto_atTop_mono hH (tendsto_natCast_atTop_atTop.comp hs))
  have qm : allTests B Q m := by
    intro t ht
    refine ⟨(hq.reads t ht).cyl, nonpos_iff_eq_zero.mp ?_⟩
    have c0 : Tendsto (fun i : Board × ℕ => ENNReal.ofReal (small i.2)) U (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs)
    exact le_of_tendsto_of_tendsto' (conv t ((hq.reads t ht).extend b.slots_used)) c0
      (fun i => ENNReal.ofReal_le_ofReal (nq i t ht))
  have rn : ∀ᶠ i in (U : Filter (Board × ℕ)), ∀ t ∈ R, (x i).error t ≤ ε := by
    rw [eventually_all_finite hr.finite]
    intro t ht
    have ct := conv t ((hr.reads t ht).extend b.slots_used)
    rw [(Model.has_iff.mp (h m qm hm t ht)).2] at ct
    filter_upwards [ct.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))] with i hi
    exact (ENNReal.ofReal_le_ofReal_iff he.le).mp hi.le
  obtain ⟨i,hi⟩ := rn.exists
  exact nr i hi

lemma near {b : Board} {Q R : Set (Test B.geo)}
    (hq : Supported b.slots Q) (hr : Supported b.slots R)
    (h : ∀ m, allTests B Q m → allTests B R m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ᶠ H in atTop, ∀ (X : AL) (x : State B.geo X.lab) (draw : X → Ω),
      Ready B b H x draw → Near x draw Q η → Near x draw R ε := by
  obtain ⟨η,hη,a⟩ := near_hot (S := ∅) hq hr (fun m hm _ => h m hm) he
  exact ⟨η,hη,a.mono (fun _ ha X x d r => ha X x d r (fun _ hi => hi.elim))⟩

end Export
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
