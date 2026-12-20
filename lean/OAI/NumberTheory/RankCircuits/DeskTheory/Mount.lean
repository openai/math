module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Meter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace Reel

/-- We can establish an anchor at h redundantly. -/
def Anchor (x : Reel C Ω α) (h : ℝ) : Prop :=
  ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core h) x.port

end Reel

namespace Lab

variable [Finite Ω] [Nonempty Ω]
variable (L : Lab C v P)

/-- Meter the reel using a particular anchor. May include additional
cost for establishing the anchor if it's not already recoverable. -/
def raw (x : Reel C Ω α) (h : ℝ) (t : Test P α) (s : Clock) :=
  L.meter h ((x.shot s).cfg + send h x.port) x.port t - (x.shot s).q

def mount (x : Reel C Ω α) (h : ℝ) (t : Test P α) := limUnder horizon (L.raw x h t)

variable {x : Reel C Ω α} {h : ℝ} {t : Test P α}

omit [NumberField K] [Finite Ω] [Nonempty Ω] in
lemma mount_plug {X : Config S K Ω} (hx : X.Valid) (h : ℝ) (p : Ω → α) :
    Plug h (X + send h p) p :=
  ⟨hx.add good_send, holds_record.add_left⟩

lemma raw_add (hx : x.Pulse) (h : ℝ) (t u : Test P α) :
    L.raw x h t ≤ᶠ[horizon] L.raw x h (t+u) := by
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_add (mount_plug (hx.valid hs) h x.port) t u) le_rfl

lemma raw_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    Tendsto (L.raw x h t) horizon (𝓝 (x.price v (send h id + manifest S K t))) := by
  apply (hx.tendsto v (good_send.add (good_manifest _ _ _))).congr'
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [raw, L.meter_plain (mount_plug (hx.valid hs) _ _) ht, stage,
    Shot.bill, Reel.trial_cfg, Reel.trial_q, map_add, pull_full, add_assoc]

lemma majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧ ∀ x : Reel C Ω α, x.Roll → ∀ h,
      L.raw x h t ≤ᶠ[horizon] L.raw x h u := by
  obtain ⟨u,hu,g⟩ := L.meter_majorant (Ω := Ω) t
  refine ⟨u,hu,fun x hx h => ?_⟩
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (by simpa using g (mount_plug (hx.valid hs) h x.port) 0) le_rfl

private lemma lim_between {f g k : Clock → ℝ} (hl : Light f) {a b : ℝ}
    (ha : Tendsto g horizon (𝓝 a)) (hb : Tendsto k horizon (𝓝 b))
    (lo : g ≤ᶠ[horizon] f) (hi : f ≤ᶠ[horizon] k) :
    Tendsto f horizon (𝓝 (limUnder horizon f)) := by
  have h : ∀ᶠ s in horizon, f s ∈ Set.Icc (a-1) (b+1) := by
    filter_upwards [lo, hi, ha.eventually (le_mem_nhds (sub_lt_self a zero_lt_one)),
      hb.eventually (ge_mem_nhds (lt_add_of_pos_right b zero_lt_one))]
      with _ l r u v
    exact ⟨le_trans u l,le_trans r v⟩
  obtain ⟨_,_,t⟩ := hl.compact isCompact_Icc h
  rwa [t.limUnder_eq]

lemma tendsto_mount (hx : x.Roll) (h : ℝ) (t : Test P α) :
    Tendsto (L.raw x h t) horizon (𝓝 (L.mount x h t)) := by
  obtain ⟨u,g,k⟩ := L.majorant (Ω := Ω) t
  exact lim_between (hx.light.map (fun s =>
    L.meter h (s.cfg + send h x.port) x.port t - s.q))
    (L.raw_plain hx h (map_zero _)) (L.raw_plain hx h g)
    (by simpa using L.raw_add hx.toPulse h 0 t) (k x hx h)

lemma mount_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    L.mount x h t = x.price v (send h id + manifest S K t) :=
  tendsto_nhds_unique (L.tendsto_mount hx h t) (L.raw_plain hx h ht)

lemma mount_anchor (hx : x.Roll) (ha : x.Anchor h) {k} (hb : x.Anchor k) (t : Test P α) :
    L.mount x h t = L.mount x k t := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h t)
  refine (L.tendsto_mount hx k t).congr' ?_
  filter_upwards [Clock.eventually_ge 0, ha, hb] with s hs a b
  have u := mount_plug (hx.valid hs) h x.port
  have r := mount_plug (hx.valid hs) k x.port
  let g := @good_send S K _ Ω α h x.port
  let j := @good_send S K _ Ω α k x.port
  have z := r.add g
  rw [add_right_comm] at z
  unfold raw
  rw [L.meter_same u (u.add j) b.add.cert,
    L.meter_anchor (u.add j) z, L.meter_same r (r.add g) a.add.cert, add_right_comm]

lemma mount_mono (hx : x.Roll) {u : Test P α}
    (g : t ≤ u) (d : ∀ r ∈ t, h ≤ r.depth) :
    L.mount x h t ≤ L.mount x h u := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hx h t) (L.tendsto_mount hx h u)
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_mono (mount_plug (hx.valid hs) _ _) g d) le_rfl

lemma mount_chase (hx : x.Roll) {y : Reel C Ω α} (hy : y.Roll)
    {d : ℝ} (c : Reel.Chase x y (manifest S K t) d) (ht : tape t = 0)
    (h : ℝ) (u : Test P α) :
    L.mount x h (t+u) = L.mount y h u + d := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h (t+u))
  refine ((L.tendsto_mount hy h u).add_const d).congr' ?_
  filter_upwards [Clock.eventually_ge 0, c.recover,c.fee] with s hs m q
  have g := (mount_plug (hx.valid hs) h x.port).stage t
  unfold raw
  rw [q,c.port,L.meter_add_plain ht u (x := (x.shot s).cfg + send h x.port)]
  rw [L.meter_same (mount_plug (hy.valid hs) h x.port) g]
  · ring
  · rw [stage,add_right_comm (x.shot s).cfg]
    exact m.add_right _

lemma raw_eq_meter {s : Clock} {X : Config S K Ω} (g : Plug h X x.port)
    (m : Match X ((x.shot s).cfg + send h x.port)) (hs : (x.shot s).cfg.Valid)
    (t : Test P α) :
    L.raw x h t s = L.meter h X x.port t - (x.shot s).q := by
  rw [L.meter_same g (mount_plug hs _ _) m]; rfl

variable [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β}

lemma mount_prod (hx : x.Roll) (hy : y.Roll) (h : ℝ) (t : Test P α) (u : Test P β) :
    L.mount (x.prod y) h (t.pull Prod.fst + u.pull Prod.snd) =
      L.mount x h t + L.mount y h u := by
  apply tendsto_nhds_unique (L.tendsto_mount (hx.prod hy) h _)
  refine ((L.tendsto_mount hx h t).add (L.tendsto_mount hy h u)).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  have g := mount_plug (hx.valid hs) h x.port
  have j := mount_plug (hy.valid hs) h y.port
  rw [L.raw_eq_meter ⟨g.valid.prod j.valid,Reel.prod_holds g.port j.port⟩ _
    ((hx.prod hy).valid hs)]
  · rw [Reel.prod_port, Reel.prod_shot, Shot.q_prod, L.meter_prod g j, add_sub_add_comm]
    rfl
  · rw [Reel.prod_port, Reel.prod_shot, Shot.cfg_prod, Config.prod, map_add, map_add, add_add_add_comm]
    exact (match_prod h x.port y.port).add_left _

lemma mount_iso {e E} (i : x.Iso y e E) (hy : y.Roll) (h : ℝ) (t : Test P β) :
    L.mount x h (t.pull e) = L.mount y h t := by
  apply tendsto_nhds_unique (L.tendsto_mount (i.roll hy) h _)
  refine (L.tendsto_mount hy h t).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  unfold raw
  rw [← L.meter_iso (mount_plug (hy.valid hs) h y.port) E _ i.port t,
    map_add, pull_send, ← i.port, i.shot, Shot.cfg_pull, Shot.q_pull]
  have eq : send h (e ∘ x.port) = (send h x.port : Config S K Ω) :=
    record_congr _ (fun a b => e.injective.eq_iff)
  rw [eq]

lemma mount_bound (x : Reel C Ω α) (hx : x.Roll) (h : ℝ) (t : Test P α) :
    ∃ b, ∀ y : Reel C Ω α, y.Roll → x.Reaches y → L.mount y h t ≤ b := by
  obtain ⟨u,p,q⟩ := L.majorant (Ω := Ω) t
  refine ⟨L.mount x h u, fun y hy r => ?_⟩
  apply (le_of_tendsto_of_tendsto (L.tendsto_mount hy h t) (L.tendsto_mount hy h u)
    (q y hy h)).trans
  rw [L.mount_plain hx h p, L.mount_plain hy h p]
  exact hx.reaches_le hy r v (good_send.add (good_manifest _ _ _))

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
