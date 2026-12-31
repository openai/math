module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Sail
public import OAI.NumberTheory.Langlands.LatticeModifications.Swivel
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
import OAI.NumberTheory.Langlands.LatticeModifications.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.Mist
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Across
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

/-! Movement of songs and anchors along jogs. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Author
open Supply Filter FieldSetup Scope Quake Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q r : l.Quake} {s t : Bool}

def smallD (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

structure Sounding (g : q.Pair → r.Pair) (d : ℕ → ℝ) : Prop where
  tier (x n) : x.Tier n → (g x).Tier (n + 1)
  ferry (n : ℕ) : ∀ᶠ m in atTop, ∀ x, x.Anchored (d n) n → (g x).Anchored (smallD m) m

structure Passes (J : S.Jog) (q r : l.Quake) : Prop where
  east : ∃ (g : q.Pair → r.Pair) (d : ℕ → ℝ),
    (∀ x, J.Rel x (g x)) ∧ Sounding g d ∧
    (d = smallD ∨ q.shape.Ordinary ∧ ∃ h ≥ (1 : ℝ), d = fun _ => h)
  west : ∃ g : r.Pair → q.Pair, (∀ x, J.Rel (g x) x) ∧ Sounding g smallD

def Mild (f : q.String s ≃ r.String t) :=
  ∀ ⦃d : ℝ⦄, 0 ≤ d → ∀ x y, Synch ((p : ℝ) * d) x y → Synch d (f x) (f y)

lemma geFrob {d : ℝ} (hd : 0 ≤ d) : d ≤ (p : ℝ) * d := by
  exact le_mul_of_one_le_left hd (by exact_mod_cast p.prop.one_lt.le)

lemma seed {f : q.String s ≃ r.String t}
    (hr : r.Open) (hf : Strand 0 f) :
    ∃ g : q.Pair → r.Pair, (∀ x, (g x).string t = f (x.string s)) ∧
      (∀ x, x.label = (g x).label) ∧ ∀ x n, x.Tier n → (g x).Tier (n + 1) := by
  choose g hg using fun x : q.Pair =>
    (hr.complete t).2 ⟨f (x.string s), x.label⟩
  have str x : (g x).string t = f (x.string s) :=
    congrArg Site.string (hg x)
  have lab x : x.label = (g x).label := (congrArg Site.label (hg x)).symm
  refine ⟨g, str, lab, fun x n hn => ⟨lab x ▸ (hn.mono n.le_succ).label, fun a => ?_⟩⟩
  unfold Bounded
  rw [Pair.tip (g x) a t, str]
  exact_mod_cast hf.bounded (hn.bound s)

lemma passes_leg {J : S.Jog} {f : q.String s ≃ r.String t}
    (hq : q.Open) (hr : r.Open) (ord : q.shape.Ordinary)
    (rel : ∀ (x : q.Pair) (y : r.Pair), x.label = y.label →
      y.string t = f (x.string s) → J.Rel x y)
    (hf : Strand 0 f) (ma : Mild f) (mb : Mild f.symm) :
    Passes J q r := by
  have := tilt_separable p
  constructor
  · obtain ⟨g, sg, lg, tg⟩ := seed hr hf
    -- Going forward: the target need not be ordinary. Seed far enough past its toll.
    obtain ⟨D, hD, left⟩ := hr.anchor_across 1
    refine ⟨g, fun _ => (p : ℝ) * D, fun x => rel _ _ (lg x) (sg x),
      ⟨tg, fun n => ?_⟩, Or.inr ⟨ord, _, hD.trans (geFrob (by linarith)), rfl⟩⟩
    obtain ⟨k, hk⟩ := (anchor_move (fun x : q.Pair => x.string s) (fun x => (g x).string t)
      (d := (p : ℝ) * D) (d' := D)
      (fun a b h => by rw [sg, sg]; exact ma (by linarith) _ _ h) n).exists
    filter_upwards [left t k] with m across x hx
    have : smallD m ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact (across _ (hk x (hx s))).mono this le_rfl
  · obtain ⟨g, sg, lg, tg⟩ := seed hq hf.symm
    refine ⟨g, fun x => rel _ _ (lg x).symm (by rw [sg, Equiv.apply_symm_apply]), tg, ?_⟩

    -- Going back to the ordinary side: even a shallow anchor window transfers,
    -- losing a factor at most p. The ordinary quake has no toll.
    intro n
    let d : ℝ := smallD n / p
    have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hd : 0 < d := by unfold d smallD; positivity
    have hm (a : Bool) := anchor_move (fun x : r.Pair => x.string t) (fun x => (g x).string a)
      (d := smallD n) (d' := d)
      (fun x y h => (ordinary_pair ord (g x) s a).synch
        (ordinary_pair ord (g y) s a) (by
          rw [sg, sg]
          exact mb hd.le _ _ (by rwa [show (p : ℝ) * d = smallD n by
            unfold d; field_simp]))) n
    have small : Tendsto smallD atTop (nhds 0) := by
      unfold smallD
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [eventually_all.mpr hm, small.eventually (ge_mem_nhds hd)] with m hm' sm x hx
    exact (Pair.Anchored.mono (fun a => hm' a x (hx t)) sm le_rfl)

lemma Sounding.id (q : l.Quake) : Sounding (fun x : q.Pair => x) smallD where
  tier _ n h := h.mono n.le_succ
  ferry n := by
    filter_upwards [eventually_ge_atTop n] with m h x hx
    exact hx.mono (by unfold smallD; gcongr) h

lemma passes {J : S.Jog} (j : J.Links q r) (hq : q.Open) (hr : r.Open) : Passes J q r := by
  cases J with
  | still =>
    change q = r at j; subst r
    exact ⟨⟨_, _, fun _ => ⟨rfl, HEq.rfl⟩, Sounding.id _, Or.inl rfl⟩,
      _, fun _ => ⟨rfl, HEq.rfl⟩, Sounding.id _⟩
  | cross s t =>
    obtain ⟨ord, j⟩ := j
    exact passes_leg hq hr ord
      (fun x y he e => ⟨he, show Ident .. by rw [e]; exact j.ident_equiv _⟩)
      (Strand.same j)
      (fun _ hd _ _ h => j.synch (h.mono (geFrob hd)))
      (fun _ hd _ _ h => j.symm.synch (h.mono (geFrob hd)))
  | cw s t i =>
    obtain ⟨ord, _, j⟩ := j
    exact passes_leg hq hr ord
      (fun x y he e => ⟨he, show Rolls .. by rw [e]; exact j.rolls_equiv _⟩)
      (Strand.forward j)
      (fun _ hd _ _ h => j.synch hd (h.mono (geFrob hd)))
      (fun _ hd _ _ h => j.synch_symm hd h)
  | ccw s t i =>
    obtain ⟨ord, _, j⟩ := j
    exact passes_leg hq hr ord
      (fun x y he e => ⟨he, show Rolls .. from (by
        have : x.string s = j.equiv (y.string t) := by rw [e, Equiv.apply_symm_apply]
        rw [this]; exact j.rolls_equiv _)⟩)
      (Strand.backward j)
      (fun _ hd _ _ h => j.synch_symm hd h)
      (fun _ hd _ _ h => j.synch hd (h.mono (geFrob hd)))

variable [HaveSwivel] [HaveKinematics]

lemma echoed {J : S.Jog} (j : J.Links q r)
    {x : q.Pair} {y : r.Pair} (xy : J.Rel x y)
    {a b} (color : J.Color p s a t b) (hs : Ordered p q.shape s a) (ht : Ordered p r.shape t b)
    (g m k i) :
    (((x.site s).offset g).songs a m k i).Echo (((y.site t).offset g).songs b m k i) := by
  refine ⟨l.kinematics.song_sane _ (subset_closure hs) _ _ _,
    l.kinematics.song_sane _ (subset_closure ht) _ _ _, ?_⟩
  have e : ((x.site s).offset g).label = ((y.site t).offset g).label :=
    congrArg ((Offset.adel g)⁻¹ • ·) xy.1
  cases J with
  | still =>
    change q = r at j; subst r; cases eq_of_heq xy.2; obtain ⟨rfl, rfl⟩ := color
    exact Traj.Fully.refl _
  | cross =>
    obtain ⟨rfl, rfl, rfl⟩ := color
    exact l.swivel.same j.2 xy.2 e _ _ _
  | cw =>
    obtain ⟨rfl, rfl, h⟩ := color
    exact l.swivel.rotate j.2.2 xy.2 e h
      (l.kinematics.sorted (subset_closure hs) _).toReady
      (l.kinematics.sorted (subset_closure ht) _).toReady _ _
  | ccw =>
    obtain ⟨rfl, rfl, h⟩ := color
    rw [← inv_one (G := _)]
    exact (l.swivel.rotate j.2.2 xy.2 e.symm h
      (l.kinematics.sorted (subset_closure ht) _).toReady
      (l.kinematics.sorted (subset_closure hs) _).toReady _ _).symm

variable {v w : ℕ → S.QuakeShape} {l : S.Scope p} {t : Terrain l v} {u : Terrain l w}
  {f : Face} {Z : Finset ℕ} {J : ℕ → S.Jog}

omit [HaveSwivel] [HaveKinematics] in
lemma pass (h : Path f t u J Z) (z : Z) :
    Passes (J z) (t.venue.quake z) (u.venue.quake z) :=
  passes (h.runs z z.2).links (h.src.openQ _ (h.slots z.2)) (h.tgt.openQ _ (h.slots z.2))

lemma covers (h : Path f t u J Z) : Covers f t u J Z where
  echo {x y} hxy c hc hj m k i := by
    have hh := h.runs _ hj
    unfold Venue.Pose.songs Venue.Pose.site
    rw [hxy.offset]
    exact echoed hh.links (hxy.pair _) (hh.color _ hc rfl)
      (h.src.legal.chamber _ hc) (h.tgt.legal.chamber _ hc) _ _ _ _
  forward x := by
    choose g d rel sd cap using fun z => (pass h z).east
    exact ⟨⟨fun z => g z (x.pair z), x.offset⟩, ⟨fun z => rel z _, rfl⟩,
      fun n hx z => (sd z).tier _ _ (hx z)⟩
  backward y := by
    choose g rel sd using fun z => (pass h z).west
    exact ⟨⟨fun z => g z (y.pair z), y.offset⟩, ⟨fun z => rel z _, rfl⟩,
      fun n hy z => (sd z).tier _ _ (hy z)⟩

omit [HaveSwivel] [HaveKinematics] in
lemma routes {J : S.Jog} {j : ℕ} (h : Path f t u (fun _ => J) {j}) : Routes t u J j where
  west n := by
    choose g rel sd using fun z => (pass h z).west
    obtain ⟨m, hf, hm⟩ := ((eventually_all.mpr fun z => (sd z).ferry n).and
      (eventually_ge_atTop (n + 1))).exists
    refine ⟨m, fun y hy ey =>
      ⟨⟨fun z => g z (y.pair z), y.offset⟩, ?_, ?_, ⟨fun z => rel z _, rfl⟩⟩⟩
    · exact fun z => ((sd z).tier _ _ (hy z)).mono hm
    · exact fun z => hf z _ (ey z)
  east := by
    choose g d rel sd cap using fun z => (pass h z).east
    let a : ({j} : Finset ℕ) := ⟨j, Finset.mem_singleton_self _⟩
    have : East t u J j (fun x n => x.Anchored (d a n) n) := by
      intro n
      obtain ⟨m, hf, hm⟩ := ((eventually_all.mpr fun z => (sd z).ferry n).and
        (eventually_ge_atTop (n + 1))).exists
      refine ⟨m, fun x hx ex =>
        ⟨⟨fun z => g z (x.pair z), x.offset⟩, ?_, ?_, ⟨fun z => rel z _, rfl⟩⟩⟩
      · exact fun z => ((sd z).tier _ _ (hx z)).mono hm
      · intro z
        have e : z = a := Subtype.ext (Finset.mem_singleton.mp z.2)
        subst z
        exact hf a _ (ex a)

    rcases cap a with e|⟨o, b, hb, e⟩
    · rw [e] at this
      exact Or.inl this
    · rw [e] at this
      exact Or.inr ⟨o, _, hb, this⟩

public theorem sailing : SailKit where
  covers := covers
  routes := routes

end OAI.NumberTheory.Langlands.LatticeModifications.Author
