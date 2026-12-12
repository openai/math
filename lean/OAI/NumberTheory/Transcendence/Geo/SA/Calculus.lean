module

public import OAI.NumberTheory.Transcendence.Geo.SA.Defs

/-! # Calculus of semialgebraic definability

Below, maps which are SA are precisely morphisms of the corresponding
"definable" spaces. The designated coordinates are available to make atomic
formulas; we prove a substitution principle showing that more generally
all SA functions can be used throughout.

See also the automation for these rules in later files.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Geo

open SACoord

variable {k l : Set ℝ} {X Y Z : Type*} [SACoord X] [SACoord Y] [SACoord Z]

namespace SACoord

lemma id_real : isCoord (fun x : ℝ => x) := rfl

lemma fst {c : X → ℝ} (h : isCoord c) : isCoord (fun p : X × Y => c p.1) :=
  Or.inl ⟨c,h,rfl⟩

lemma snd {c : Y → ℝ} (h : isCoord c) : isCoord (fun p : X × Y => c p.2) :=
  Or.inr ⟨c,h,rfl⟩

lemma snd_real : isCoord (Prod.snd : X × ℝ → ℝ) := snd id_real

end SACoord

namespace SA

variable {p q : X → Prop}

lemma Raw.congr (hp : Raw k p) (h : ∀ x, p x ↔ q x) : Raw k q := by
  rwa [← show p = q from funext fun x => propext (h x)]

lemma Raw.or (hp : Raw k p) (hq : Raw k q) : Raw k (fun x => p x ∨ q x) :=
  (hp.not.and hq.not).not.congr fun _ => not_or.symm.not.trans not_not

/-- Rename all coordinates. Supports both projections and extensions from
subspaces by using a correspondence. -/
lemma Raw.rename (hp : Raw k p) (r : X → Y → Prop)
    (hr : ∀ ⦃c⦄, isCoord c → ∃ d, isCoord d ∧ ∀ x y, r x y → c x = d y) :
    ∃ p', Raw k p' ∧ ∀ x y, r x y → (p x ↔ p' y) := by
  induction hp generalizing Y with
  | atom h ha hb hc =>
    obtain ⟨a,ha',ea⟩ := hr ha
    obtain ⟨b,hb',eb⟩ := hr hb
    obtain ⟨c,hc',ec⟩ := hr hc
    exact ⟨_, .atom h ha' hb' hc',
      fun x y e => by beta_reduce; rw [ea x y e, eb x y e, ec x y e]⟩
  | and _ _ ih ij =>
    obtain ⟨_,ha,ea⟩ := ih r hr
    obtain ⟨_,hb,eb⟩ := ij r hr
    exact ⟨_, ha.and hb, fun x y e => and_congr (ea x y e) (eb x y e)⟩
  | not _ ih =>
    obtain ⟨_,ha,ea⟩ := ih r hr
    exact ⟨_, ha.not, fun x y e => (ea x y e).not⟩
  | ex _ ih =>
    obtain ⟨_,ha,ea⟩ := ih (fun p (q : Y × ℝ) => r p.1 q.1 ∧ p.2 = q.2) (by
      rintro _ (⟨c,hc,rfl⟩|⟨c,hc,rfl⟩)
      · obtain ⟨_,hd,ed⟩ := hr hc
        exact ⟨_,fst hd, fun _ _ h => ed _ _ h.1⟩
      · exact ⟨_,snd hc, fun _ _ h => congrArg c h.2⟩)
    exact ⟨_, ha.ex, fun x y e => exists_congr fun t => ea _ _ ⟨e,rfl⟩⟩

lemma Raw.pull (hp : Raw k p) (f : Y → X)
    (hf : ∀ ⦃c⦄, isCoord c → isCoord (fun y => c (f y))) :
    Raw k (fun y => p (f y)) := by
  obtain ⟨_,h,e⟩ := hp.rename (fun x y => x = f y)
    (fun c hc => ⟨_,hf hc, fun _ _ => congrArg c⟩)
  exact h.congr fun y => (e _ y rfl).symm

lemma Raw.plug {p : X × ℝ → Prop} (hp : Raw k p) {f : X → ℝ}
    (hf : SA k f) : Raw k (fun x => p (x, f x)) := by
  refine (hp.and (hf.coord id_real)).ex.congr fun x => ?_
  simp

variable {f : X → Y}

lemma real_iff {a : X → ℝ} :
    SA k a ↔ Raw k (fun p : X × ℝ => a p.1 = p.2) := by
  refine ⟨fun h => h.coord id_real, fun h => ⟨fun c hc => ?_⟩⟩
  change c = id at hc
  subst c
  exact h

lemma by_coord :
    SA k f ↔ ∀ ⦃c⦄, isCoord c → SA k (fun x => c (f x)) :=
  ⟨fun h _ hc => real_iff.2 (h.coord hc),
    fun h => ⟨fun _ hc => real_iff.1 (h hc)⟩⟩

lemma of_coord {c : X → ℝ} (h : isCoord c) : SA k c :=
  real_iff.2 (.atom .eq (fst h) snd_real snd_real)

lemma self : SA k (fun x : X => x) :=
  by_coord.2 fun _ => of_coord

lemma pre_fst (hf : SA k f) : SA k (fun p : X × Z => f p.1) := by
  refine ⟨fun c hc => (hf.coord hc).pull (fun p : (X × Z) × ℝ => (p.1.1, p.2)) ?_⟩
  rintro _ (⟨d,hd,rfl⟩|⟨d,hd,rfl⟩)
  · exact fst (fst hd)
  · exact snd hd

lemma prod_mk {g : X → Z} (hf : SA k f) (hg : SA k g) :
    SA k (fun x => (f x, g x)) := by
  constructor
  rintro _ (⟨d,hd,rfl⟩|⟨d,hd,rfl⟩)
  · exact hf.coord hd
  · exact hg.coord hd

lemma Atomic.raw {r} (h : Atomic k r) {a b c : X → ℝ}
    (ha : SA k a) (hb : SA k b) (hc : SA k c) :
    Raw k (fun x => r (a x) (b x) (c x)) :=
  ((((Raw.atom h (fst (fst snd_real)) (fst snd_real) snd_real).plug
     hc.pre_fst.pre_fst).plug hb.pre_fst).plug ha)

lemma Raw.comp (hp : Raw k p) {f : Y → X} (hf : SA k f) :
    Raw k (fun y => p (f y)) := by
  induction hp generalizing Y with
  | atom h ha hb hc =>
    exact h.raw (by_coord.1 hf ha) (by_coord.1 hf hb) (by_coord.1 hf hc)
  | and _ _ ih ij => exact (ih hf).and (ij hf)
  | not _ ih => exact (ih hf).not
  | ex _ ih => exact (ih (hf.pre_fst.prod_mk (of_coord snd_real))).ex

lemma comp {g : Y → Z} (hg : SA k g) (hf : SA k f) :
    SA k (fun x => g (f x)) :=
  ⟨fun _ hc => (hg.coord hc).comp (hf.pre_fst.prod_mk (of_coord snd_real))⟩

lemma real_zero : SA k (fun _ : X => (0:ℝ)) :=
  real_iff.2 ((Raw.atom .zero snd_real snd_real snd_real).congr fun _ => eq_comm)

lemma real_one : SA k (fun _ : X => (1:ℝ)) :=
  real_iff.2 ((Raw.atom .one snd_real snd_real snd_real).congr fun _ => eq_comm)

lemma of_mem {t : ℝ} (h : t ∈ k) : SA k (fun _ : X => t) :=
  real_iff.2 ((Raw.atom (.param t h) snd_real snd_real snd_real).congr fun _ => eq_comm)

lemma Raw.sa (hp : Raw k p) : SA k p := by
  classical
  refine ⟨fun c hc => ?_⟩
  change c = (fun a => if a then 1 else 0) at hc
  subst c
  have h : Raw k (fun x : X × ℝ => p x.1) := hp.comp self.pre_fst
  refine ((h.and (real_iff.1 real_one)).or (h.not.and (real_iff.1 real_zero))).congr ?_
  intro x
  by_cases e : p x.1 <;> simp [e]

lemma raw (hp : SA k p) : Raw k p := by
  classical
  have h := hp.coord (show isCoord (fun a : Prop => if a then 1 else 0) from rfl)
  refine (h.plug real_one).congr fun x => ?_
  simp

lemma prop_iff : SA k p ↔ Raw k p := ⟨raw, Raw.sa⟩

lemma congr {g : X → Y} (hf : SA k f) (h : ∀ x, f x = g x) : SA k g := by
  rwa [← funext h]

lemma congr' (hp : SA k p) (h : ∀ x, p x ↔ q x) : SA k q :=
  hp.congr fun x => propext (h x)

universe u
instance : SACoord PUnit.{u+1} where
  isCoord _ := False

lemma punit {f : X → PUnit.{u+1}} : SA k f :=
  ⟨fun _ hc => False.elim hc⟩

/-- A definable constant. -/
abbrev Const (k : Set ℝ) (x : X) := SA k (fun _ : Unit => x)

lemma const {y : Y} (h : Const k y) : SA k (fun _ : X => y) :=
  h.comp (f := fun _ => ()) punit

lemma const_univ {y : Y} : SA Set.univ (fun _ : X => y) :=
  by_coord.2 fun _ _ => of_mem trivial

lemma real_eq {a b : X → ℝ} (ha : SA k a) (hb : SA k b) :
    SA k (fun x => a x = b x) :=
  (Atomic.eq.raw ha hb hb).sa

lemma prop_const {t : Prop} : SA k (fun _ : X => t) := by
  classical
  refine by_coord.2 fun c hc => ?_
  change c = (fun a => if a then 1 else 0) at hc
  subst c
  by_cases h : t
  · exact real_one.congr fun _ => (ite_eq_left h).symm
  · exact real_zero.congr fun _ => (ite_eq_right h).symm

lemma isEmpty [IsEmpty X] : SA k f :=
  by_coord.2 fun _ _ => real_zero.congr isEmptyElim

lemma Raw.change_coeff (hp : Raw k p) (h : ∀ x ∈ k, Const l x) : Raw l p := by
  induction hp with
  | atom hr ha hb hc =>
    cases hr with
    | eq => exact .atom .eq ha hb hc
    | lt => exact .atom .lt ha hb hc
    | add => exact .atom .add ha hb hc
    | mul => exact .atom .mul ha hb hc
    | zero => exact .atom .zero ha hb hc
    | one => exact .atom .one ha hb hc
    | param t ht => exact ((of_coord ha).real_eq (const (h t ht))).raw
  | and _ _ ih ij => exact ih.and ij
  | not _ ih => exact ih.not
  | ex _ ih => exact ih.ex

lemma change_coeff (hf : SA k f) (h : ∀ x ∈ k, Const l x) : SA l f :=
  ⟨fun _ hc => (hf.coord hc).change_coeff h⟩

lemma mono (hf : SA k f) (h : k ⊆ l) : SA l f :=
  hf.change_coeff fun _ hx => of_mem (h hx)

lemma of_empty (hf : SA ∅ f) : SA k f :=
  hf.mono (Set.empty_subset _)

lemma to_univ (hf : SA k f) : SA Set.univ f :=
  hf.mono (Set.subset_univ _)

lemma app {ι : Type*} {Y : ι → Type*} [∀ i, SACoord (Y i)]
    {f : X → ∀ i, Y i} (hf : SA k f) (i : ι) :
    SA k (fun x => f x i) :=
  ⟨fun c hc => hf.coord (c := fun y => c (y i)) ⟨i,c,hc,rfl⟩⟩

end SA

end OAI.NumberTheory.Transcendence.Geo
