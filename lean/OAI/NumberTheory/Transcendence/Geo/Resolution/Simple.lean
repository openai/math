module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Family
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Wall

/-!
# Solving a simple family

Inductively suppose we can solve all families in codimension c+1.
On this basis we solve a simple family in codimension c.

With full contact, descend directly to coefficient problems,
solving simultaneously for all choices. To achieve full contact,
count the number of nonfrozen labels we exclude from the
transversality requirement. To exclude one fewer, solve a
wall-coefficient problem for such a label: afterwards we are good
wherever it is active, so the exclusion is no longer needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

lemma RegularSys.coeff {p : Sys X m} {V : Ideals X}
    (h : RegularSys x p) (hn : Neat (p x).H) (hv : Spread x V) :
    RegularSys x (fun y => (p y).coeff (V y)) := by
  have left := h.space.sup hv
  exact ⟨left, left.sup (Spread.finite_sup (Finset.range m)
    (fun j y => jets (p y).H j (p y).I ^ copies m j)
    (fun j => (h.space.jet hn h.ideal (p x).le j).pow _))⟩

namespace Family

variable {L : Family X m} {R : Finset ℕ}

def Simple (L : Family X m) : Prop :=
  ∀ x p, L.has x p → p.Simple

def Contact (L : Family X m) (R : Finset ℕ) (c : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Contact (X.border x) R c

def descent (L : Family X m) (F : Finset ℕ) (c : ℕ) : Family X (big m) where
  has x q := Fits (X.border x) F q.H (c+1) ∧
    ∃ p, L.has x p ∧ p.Expands q

lemma Valid.has_coeff (v : L.Valid F c) {p} (hp : L.has x p)
    {t} (ht : t ∈ p.topJet)
    (hm : Meets (X.border x) F (p.H ⊔ van t) (c+1)) :
    (L.descent F c).has x (p.coeff (van t)) :=
  ⟨⟨v.labels, (v.fit hp).le.trans le_sup_left, hm⟩, p, hp,
    Problem.expands_coeff (v.fit hp).clean ht hm.clean⟩

lemma Valid.descent (v : L.Valid F c) (h : L.Contact F c) :
    (L.descent F c).Valid F (c+1) where
  labels := v.labels
  fit h := h.1
  similar := by
    rintro x _ _ ⟨_,_,hp,e⟩ ⟨_,_,hp',e'⟩
    exact e.similar.symm.trans ((v.similar hp hp').trans e'.similar)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have hn := (v.fit nh.here).neat
    obtain ⟨t,ht,hm⟩ := h x _ nh.here
    obtain ⟨t,rt,rfl⟩ := Spread.extend_term t
    have rv := Spread.principal (x := x) (t := t) rt
    have jets : Spread x (fun y => (p y).topJet) :=
      reg.space.jet hn reg.ideal (p x).le _
    refine ⟨_, ?_, reg.coeff hn rv⟩
    filter_upwards [nh,jets.eventually_mem rt ht,(reg.space.sup rv).meets hm] with y hy hy' hy''
    exact v.has_coeff hy hy' hy''

lemma Solved.of_expands {K : Family X (big m)}
    (solve : K.Solved gentle) (hn : ¬ gentle)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Expands q) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine .finish (fun x p hp => ?_)
    obtain ⟨q,hq,h⟩ := rel x p hp
    exact h.not_bad hn (done x q hq)
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,h⟩ := rel x p hp
      exact h.permit hn (s.center x).neat (ok x q hq)
    refine .step s ok' (ih ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,h⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,h.turn (ok'.accept hp)⟩

lemma full_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Contact F c) : L.Solved gentle := by
  by_cases hg : gentle
  · exact .finish (fun x p hp => (h x p hp).not_bad (v.fit hp) hg (hm hg))
  · have solv := ind (gentle := gentle) dim (v.descent h) fun hh => (hg hh).elim
    refine Solved.of_expands solv hg (fun x p hp => ?_)
    obtain ⟨t,ht,meet⟩ := h x p hp
    exact ⟨_, v.has_coeff hp ht meet, Problem.expands_coeff (v.fit hp).clean ht meet.clean⟩

def wall (L : Family X m) (i : ℕ) : Family X (big m) where
  has x q := ∃ p, L.has x p ∧ p.Wall (X.border x) i q

variable {i : ℕ}

lemma Valid.wall (v : L.Valid F c) (old : i ∈ X.labels) (hi : i ∉ F) :
    (L.wall i).Valid (insert i F) (c+1) where
  labels := Finset.insert_subset old v.labels
  fit := by
    rintro x q ⟨p,hp,h⟩
    rw [h.space]
    exact (v.fit hp).wall old hi
  similar := by
    rintro x _ _ ⟨_,hp,h⟩ ⟨_,hp',h'⟩
    exact h.similar h' (v.similar hp hp')
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have rw : Spread x (fun y => (X.border y).wall i) := Spread.wall i
    have rc : RegularSys x (fun y => (p y).cut (X.border y) i) :=
      ⟨reg.space, reg.ideal.sup (rw.pow m)⟩
    refine ⟨fun y => (p y).wallCoeff (X.border y) i, ?_,
      rc.coeff (v.fit nh.here).neat rw⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,Problem.wall_coeff (v.fit hy) hi⟩

lemma Contact.after (h : L.Contact R c) (v : L.Valid F c)
    {s : Step X Y} (ok : L.Allows gentle s) :
    (L.after s).Contact R c := by
  rintro y _ ⟨p,hp,rfl⟩
  exact (h _ p hp).turn (v.fit hp).neat (s.cross y) (ok.accept hp)

lemma Solved.of_wall {K : Family X (big m)} (solve : K.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact (insert i R) c)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Wall (X.border x) i q)
    (cont : ∀ {X : Scene k} {L : Family X m}, X.DimLE d → L.Valid F c →
      R ⊆ X.labels → L.Contact R c → L.Solved gentle) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine cont dim v old (fun x p hp => ?_)
    obtain ⟨q,hq,w⟩ := rel x p hp
    exact (h x p hp).remove (v.fit hp) le
      (fun hi bad => done x q hq ((w.bad hm).mpr ⟨bad,hi⟩))
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,w⟩ := rel x p hp
      exact w.permit hm (s.center x).neat (ok x q hq)
    refine .step s ok' (ih (s.dim dim) (v.after ok') (old.trans s.labels)
      (h.after v ok') ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,w⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,w.turn (s.cross y) (ok.accept hq)⟩

lemma solve_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact R c) : L.Solved gentle := by
  induction R using Finset.strongInductionOn generalizing X with
  | _ R ih =>
    by_cases hr : R ⊆ F
    · exact full_contact ind dim v hm (hr.antisymm le ▸ h)
    obtain ⟨i,hi,hf⟩ := Finset.not_subset.mp hr
    have le' : F ⊆ R.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hf hj, le hj⟩
    have solv := ind (gentle := gentle) dim (v.wall (old hi) hf)
      (fun hg => by rw [hm hg, big_one])
    rw [← Finset.insert_erase hi] at h
    refine Solved.of_wall solv dim v hm le' ((R.erase_subset i).trans old) h ?_
      (fun dim v => ih _ (Finset.erase_ssubset hi) dim v le')
    intro x p hp
    have w := Problem.wall_coeff (v.fit hp) hf
    exact ⟨_, ⟨_,hp,w⟩, w⟩

lemma solve_simple (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Simple) : L.Solved gentle :=
  solve_contact ind dim v hm v.labels le_rfl
    (fun x p hp => (h x p hp).contact (v.fit hp).clean)

end Family

end OAI.NumberTheory.Transcendence.Resolution
