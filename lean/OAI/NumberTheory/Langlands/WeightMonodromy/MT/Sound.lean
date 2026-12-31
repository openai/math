module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Repair
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic

/-!
# Soundness for readings

Finite-list logical implications on candidates apply in every model.
This also works with a bound on a conclusion's displacement, giving a
convenient closure result.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Filter Topology

variable {G : Geo finiteKit} {d : Record G} {B : Bank}

lemma Sound.bound [FiniteAPI G] (hd : Sound d)
    (L : List (Test G)) (hL : ∀ u ∈ L, d u = 0)
    (t : Test G) {c : ℝ}
    (h : ∀ s : Scene G, (∀ u ∈ L, s.Has u) → s.error t ≤ c) :
    d t ≤ ENNReal.ofReal c := by
  suffices hp : ∀ ε : ℝ, 0 < ε → d t ≤ ENNReal.ofReal (2 * ε + c) by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal (2 * ε + c)) := ENNReal.continuous_ofReal.comp
      ((continuous_const.mul continuous_id').add continuous_const)
    have : d t ≤ ENNReal.ofReal (2 * 0 + c) := ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      (mem_of_superset self_mem_nhdsWithin fun ε => hp ε)
    simpa only [mul_zero,zero_add] using this
  intro ε hε
  obtain ⟨η,hη,hr⟩ := repair L (le_refl (0 : ℝ)) hε
  by_contra! ht
  have he : ∀ᶠ e in 𝓝 d, ENNReal.ofReal (2 * ε + c) < e t :=
    (continuous_apply t).continuousAt.eventually (lt_mem_nhds ht)
  have hi : ∀ᶠ e in 𝓝 d, ∀ u ∈ L, e u < ENNReal.ofReal η := by
    have hf : {u | u ∈ L}.Finite := List.finite_toSet L
    apply (eventually_all_finite hf).mpr
    intro u hu
    have hu' : d u < ENNReal.ofReal η := (hL u hu).symm ▸ ENNReal.ofReal_pos.mpr hη
    exact (continuous_apply u).continuousAt.eventually (gt_mem_nhds hu')
  obtain ⟨_,⟨hbad,hsmall⟩,⟨s,rfl⟩⟩ :=
    mem_closure_iff_nhds.mp hd _ (he.and hi)
  obtain ⟨b,hb⟩ := s.low
  obtain ⟨y,hy,hread,hmove,-⟩ := hr s.A.lab s.x s.draw b hb
    (fun u hu => (ENNReal.ofReal_le_ofReal_iff hη.le).mp (hsmall u hu).le)
  have hc : miss t.r y (t.f ∘ s.draw) ≤ c :=
    h ⟨s.A,y,s.draw,b,hy.low hb⟩ hread
  rw [dist_comm] at hmove
  exact hbad.not_ge (ENNReal.ofReal_le_ofReal <|
    (miss_le t.r s.x y (t.f ∘ s.draw)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hmove (by norm_num)) hc))

lemma Sound.prove [FiniteAPI G] (hd : Sound d)
    (L : List (Test G)) (hL : ∀ u ∈ L, d u = 0)
    (t : Test G)
    (h : ∀ s : Scene G, (∀ u ∈ L, s.Has u) → s.Has t) :
    d t = 0 := by
  have he (s) (hs : ∀ u ∈ L, Scene.Has s u) :
      s.error t ≤ 0 := (Scene.has_iff.mp (h s hs)).le
  simpa only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] using hd.bound L hL t he

namespace Model

variable [FiniteAPI B.geo] {A C D : AL} {m : Model B}
variable {r : Em B.geo A} {f : Ω → A}
variable {q : Em B.geo C} {g : Ω → C}
variable {t : Em B.geo D} {v : Ω → D}

/-- Transfer principle (one premise). -/
lemma Read.yields (hf : m.Read r f) (hg : Cyl g)
    (h : ∀ s : Scene B.geo, Sees r s.x (f ∘ s.draw) → Sees q s.x (g ∘ s.draw)) :
    m.Read q g := by
  refine ⟨hg,m.sound.prove [test r f] ?_ _ ?_⟩
  · intro u hu
    rw [List.mem_singleton.mp hu]
    exact hf.2
  · exact fun s hs => h s (hs _ List.mem_cons_self)

lemma Read.yields₂ (hf : m.Read r f) (hg : m.Read q g) (hv : Cyl v)
    (h : ∀ s : Scene B.geo, Sees r s.x (f ∘ s.draw) → Sees q s.x (g ∘ s.draw) →
      Sees t s.x (v ∘ s.draw)) :
    m.Read t v := by
  refine ⟨hv,m.sound.prove [test r f, test q g] ?_ _ ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with he|hu
    · rw [he]; exact hf.2
    · rw [List.mem_singleton.mp hu]; exact hg.2
  · exact fun s hs => h s (hs _ List.mem_cons_self)
      (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))

lemma Has.conclude {ι : Type*} [Finite ι] (l : ι → Test B.geo)
    (hl : ∀ i, m.Has (l i)) (hf : Cyl f)
    (h : ∀ s : Scene B.geo, (∀ i, s.Has (l i)) → Sees r s.x (f ∘ s.draw)) :
    m.Read r f := by
  let := Fintype.ofFinite ι
  refine ⟨hf,m.sound.prove ((Finset.univ : Finset ι).toList.map l) ?_ _ ?_⟩
  · intro u hu
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hu
    exact (has_iff.mp (hl i)).2
  · exact fun s hs => h s fun i => hs _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)

/-- Readings being closed in the probe variable. -/
lemma Read.limit {ι : Type*} {l : Filter ι} [l.NeBot] (p : ι → Em B.geo A)
    (hp : Tendsto p l (𝓝 r)) (h : ∀ᶠ i in l, m.Read (p i) f) :
    m.Read r f := by
  obtain ⟨_,hi⟩ := h.exists
  refine ⟨hi.cyl, ?_⟩
  have ht : Tendsto (fun i => ENNReal.ofReal (2 * dist r (p i))) l (𝓝 0) := by
    have e : Tendsto (fun i => 2 * dist r (p i)) l (𝓝 (2 * dist r r)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.dist hp)
    simpa only [Function.comp_def,dist_self,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp e
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto ht ?_)
  filter_upwards [h] with i hi
  refine m.sound.bound [test (p i) f] ?_ _ ?_
  · intro u hu
    rw [List.mem_singleton.mp hu]
    exact hi.2
  · intro s hs
    have he : Sees (p i) s.x (f ∘ s.draw) := hs _ List.mem_cons_self
    have hle := miss_le_right r s.x (p i) (f ∘ s.draw)
    rw [he.zero,add_zero] at hle
    exact hle

lemma Read.mono (hf : m.Read r f) {q} (h : q ≤ r) : m.Read q f :=
  hf.yields hf.cyl fun _ he => he.mono h

lemma read_const (m : Model B) (r : Em B.geo A) (a : A) :
    m.Read r (fun _ => a) := by
  refine ⟨ReadsOnly.const a, m.sound.prove [] (by simp) _ ?_⟩
  exact fun s _ => Sees.const r s.x a

lemma Read.add {g : Ω → A} (hf : m.Read r f) (hg : m.Read r g) :
    m.Read r (fun ω => f ω + g ω) :=
  hf.yields₂ hg (hf.cyl.map₂ hg.cyl (· + ·)) fun _ he he' => he.add he'

lemma Read.neg (hf : m.Read r f) : m.Read r (fun ω => -f ω) :=
  hf.yields (hf.cyl.map (-·)) fun _ he => he.neg

lemma Read.sub {g : Ω → A} (hf : m.Read r f) (hg : m.Read r g) :
    m.Read r (fun ω => f ω - g ω) :=
  hf.yields₂ hg (hf.cyl.map₂ hg.cyl (· - ·)) fun _ he he' => he.sub he'

lemma Read.comp (hf : m.Read r f) (e : A →+ C) (he : Sees q r.state e) :
    m.Read q (fun ω => e (f ω)) :=
  hf.yields (hf.cyl.map e) fun _ hy => hy.comp e he

variable {α : Type} [AddCommGroup α] [Finite α]

/-- Each angular fragment from `Values` and its residual are transparent
on their respective sides. -/
lemma clear_frag (m : Model B) {S : Set ℕ} {f : Ω → α} (hf : Uses S f)
    {s : Cut} (hs : MeasurableSet s) :
    m.Clear sᶜ (frag s f) ∧ m.Clear s (fun ω => f ω - frag s f ω) := by
  have hg := (hf.frag s).cyl
  have hp : FragSpec s (labOf α) f (frag s f) :=
    fragOn_spec _ _ (hf.mono (Set.subset_univ _))
  rcases hp.1 with ⟨he,a,hc⟩|⟨n,ps,q,hne,hf',hg'⟩
  · rw [he,hc]
    exact ⟨fun _ _ => m.read_const _ 0, fun _ _ => m.read_const _ (a - 0)⟩
  let x := Paid.frag s (labOf α) (fun i => (ps i).2) q hne
  constructor
  · intro h hh
    refine ⟨hg, m.rear _ x hh _ ?_⟩
    rw [hg']
    unfold x
    rw [Paid.rear,trim_eq hs]
    exact List.mem_cons_self
  · intro h hh
    refine ⟨hf.cyl.map₂ hg (· - ·), m.rear _ x hh _ ?_⟩
    rw [hg',hf']
    unfold x
    rw [Paid.rear,trim_eq hs]
    exact List.mem_cons_of_mem _ List.mem_cons_self

end Model

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
