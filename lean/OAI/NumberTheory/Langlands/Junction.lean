module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.UFrame.Branch
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Junctions

An embedding into a rank ultraproduct, as the relation of representing
sequence. See also `WireSys.Shadow` (similar but partial and oriented oppositely).

Used e.g. for branches: one source and a pair of steps; the second step
may only run over good indices of the first step, and then be a junction
between potentially different systems in each fiber. Consequently we
split data (just a relation) from validity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open Filter Topology
open scoped Ac

variable {C : Ac} [Tensor C] {I : Type*}

structure Junction (S : WireSys C) (T : I → WireSys C) where
  rel {X} : S.pred X → (∀ i, (T i).pred X) → Prop
  deriving Inhabited

namespace Junction

variable {S H : WireSys C} {T : I → WireSys C}

@[ext]
theorem ext {g h : S.Junction T}
    (e : ∀ {X} (p : S.pred X) x, g.rel p x ↔ h.rel p x) : g = h := by
  have : @g.rel = @h.rel := by
    funext _ p x
    exact propext (e p x)
  cases g; cases h; cases this; rfl

/-- Raw lifting. -/
structure Raw (g : S.Junction T) (U : UFrame I) : Prop where
  lifts {X} (p : S.pred X) : ∃ x, g.rel p x
  top {X} : g.rel (⊤ : S.pred X) (fun _ => ⊤)
  bot {X} : g.rel (⊥ : S.pred X) (fun _ => ⊥)
  sup {X} {p q : S.pred X} {x y} :
    g.rel p x → g.rel q y → g.rel (p ⊔ q) (fun i => x i ⊔ y i)
  inf {X} {p q : S.pred X} {x y} :
    g.rel p x → g.rel q y → g.rel (p ⊓ q) (fun i => x i ⊓ y i)
  map {X Y} (f : Mor X Y) {p x} :
    g.rel p x → g.rel (S.map f p) (fun i => (T i).map f (x i))
  pre {X Y} (f : Mor X Y) {p x} :
    g.rel p x → g.rel (S.pre f p) (fun i => (T i).pre f (x i))
  cyl (Y) {X} {p : S.pred X} {x} :
    g.rel p x → g.rel (S.ten.cyl Y p) (fun i => (T i).ten.cyl Y (x i))
  rank {X} {p : S.pred X} {x} :
    g.rel p x → Tendsto (fun i => rk (x i)) U.f (𝓝 (rk p))

/-- Validity axioms, equivalent to being an embedding into a UL. -/
structure Valid (g : S.Junction T) (U : UFrame I) : Prop extends g.Raw U where
  close {X} {p : S.pred X} {x y} :
    g.rel p x → Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 0) → g.rel p y

variable {X Y : C}

def lift (g : S.Junction T) (p : S.pred X) :=
  Classical.epsilon (g.rel p)

variable {g : S.Junction T} {U : UFrame I}

def into (Q : UL U T H) (e : S.Emb H) : S.Junction T where
  rel p x := Q.cls x = e p

lemma valid_into (Q : UL U T H) (e : S.Emb H) :
    (into Q e).Valid U where
  lifts p := Q.surj _
  top := Q.cls_top.trans e.app_top.symm
  bot := Q.cls_bot.trans e.app_bot.symm
  sup h k := (Q.cls_sup ..).trans ((congrArg₂ _ h k).trans (e.app_sup ..).symm)
  inf h k := (Q.cls_inf ..).trans ((congrArg₂ _ h k).trans (e.app_inf ..).symm)
  map _ _ _ h := (Q.cls_map ..).trans ((congrArg _ h).trans (e.app_map ..).symm)
  pre _ _ _ h := (Q.cls_pre ..).trans ((congrArg _ h).trans (e.app_pre ..).symm)
  cyl _ _ _ _ h := (Q.cls_cyl ..).trans ((congrArg _ h).trans (e.app_cyl ..).symm)
  rank {X p x} h := by
    rw [← e.rk_app p, ← show Q.cls x = e p from h]
    exact Q.tendsto_rk _
  close h d := (Q.eq_iff.mpr d).symm.trans h

namespace Valid

variable {p q : S.pred X} {x y : ∀ i, (T i).pred X}
variable (h : g.Valid U)
include h

lemma lift_rel (p : S.pred X) : g.rel p (g.lift p) :=
  Classical.epsilon_spec (h.lifts p)

lemma tendsto_dist (hx : g.rel p x) (hy : g.rel q y) :
    Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 (dist p q)) := by
  simp only [RankPP.dist_eq]
  exact (h.rank (h.sup hx hy)).sub (h.rank (h.inf hx hy))

lemma tendsto_gap (hx : g.rel p x) (hy : g.rel q y) :
    Tendsto (fun i => gap (x i) (y i)) U.f (𝓝 (gap p q)) :=
  (h.rank hx).sub (h.rank (h.inf hx hy))

lemma same (hx : g.rel p x) (hy : g.rel p y) :
    Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 0) := by
  simpa using h.tendsto_dist hx hy

lemma congr (hx : g.rel p x) (e : ∀ᶠ i in U.f, x i = y i) : g.rel p y :=
  h.close hx (tendsto_const_nhds.congr' (e.mono fun _ h => by simp [h]))

lemma tendsto_mass (X : C) :
    Tendsto (fun i => (T i).mass X) U.f (𝓝 (S.mass X)) :=
  h.rank h.top

lemma bdd : Bdd U T :=
  fun X => ⟨_, (h.tendsto_mass X).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma eq_of_le {f : S.Junction T} (k : f.Valid U)
    (l : ∀ {X : C} {p : S.pred X} {x}, g.rel p x → f.rel p x) : g = f := by
  refine Junction.ext fun p x => ⟨l, fun hx => ?_⟩
  obtain ⟨y,hy⟩ := h.lifts p
  exact h.close hy (k.same (l hy) hx)

variable (Q : UL U T H)

lemma cls_eq (hx : g.rel p x) :
    Q.cls x = Q.cls (g.lift p) :=
  Q.eq_iff.mpr (h.same hx (h.lift_rel p))

def emb : S.Emb H where
  app p := Q.cls (g.lift p)
  app_top := (h.cls_eq Q h.top).symm.trans Q.cls_top
  app_bot := (h.cls_eq Q h.bot).symm.trans Q.cls_bot
  app_sup p q := (h.cls_eq Q (h.sup (h.lift_rel p) (h.lift_rel q))).symm.trans (Q.cls_sup ..)
  app_inf p q := (h.cls_eq Q (h.inf (h.lift_rel p) (h.lift_rel q))).symm.trans (Q.cls_inf ..)
  app_map _ p := (h.cls_eq Q (h.map _ (h.lift_rel p))).symm.trans (Q.cls_map ..)
  app_pre _ p := (h.cls_eq Q (h.pre _ (h.lift_rel p))).symm.trans (Q.cls_pre ..)
  app_cyl _ _ p := (h.cls_eq Q (h.cyl _ (h.lift_rel p))).symm.trans (Q.cls_cyl ..)
  rk_app p := tendsto_nhds_unique (Q.tendsto_rk _) (h.rank (h.lift_rel p))

lemma rel_iff : g.rel p x ↔ Q.cls x = h.emb Q p :=
  ⟨h.cls_eq Q, fun e => h.close (h.lift_rel p) (Q.eq_iff.mp e.symm)⟩

lemma into_emb : into Q (h.emb Q) = g :=
  Junction.ext fun _ _ => (h.rel_iff Q).symm

lemma rect {q : S.pred Y} {y} (hx : g.rel p x) (hy : g.rel q y) :
    g.rel (S.ten.rect p q) (fun i => (T i).ten.rect (x i) (y i)) :=
  h.inf (h.cyl _ hx) (h.map _ (h.cyl _ hy))

end Valid

/-- Saturate raw lifts by metric proximity. -/
def saturate (g : S.Junction T) (U : UFrame I) : S.Junction T where
  rel p y := ∃ x, g.rel p x ∧ Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 0)

lemma saturate_rel {p : S.pred X} {x} (h : g.rel p x) : (g.saturate U).rel p x :=
  ⟨_,h,by simp⟩

lemma Raw.saturate (h : g.Raw U) : (g.saturate U).Valid U where
  lifts p := (h.lifts p).imp fun _ => saturate_rel
  top := saturate_rel h.top
  bot := saturate_rel h.bot
  sup := by
    rintro X p q _ _ ⟨x,hx,dx⟩ ⟨y,hy,dy⟩
    refine ⟨_, h.sup hx hy, squeeze_zero (fun _ => dist_nonneg) ?_ (zero_add (0:ℝ) ▸ dx.add dy)⟩
    intro i; simp only [RankPP.dist_eq]
    exact (T i).strict.mono.dist_sup ..
  inf := by
    rintro X p q _ _ ⟨x,hx,dx⟩ ⟨y,hy,dy⟩
    refine ⟨_, h.inf hx hy, squeeze_zero (fun _ => dist_nonneg) ?_ (zero_add (0:ℝ) ▸ dx.add dy)⟩
    intro i; simp only [RankPP.dist_eq]
    exact (T i).strict.mono.dist_inf ..
  map f := by
    rintro _ _ ⟨x,hx,dx⟩
    refine ⟨_, h.map f hx, squeeze_zero (fun _ => dist_nonneg) ?_ dx⟩
    intro i; simp only [RankPP.dist_eq]
    exact (T i).strict.mono.dist_map ..
  pre f := by
    rintro _ _ ⟨x,hx,dx⟩
    refine ⟨_, h.pre f hx, squeeze_zero (fun _ => dist_nonneg) ?_ dx⟩
    intro i; simp only [RankPP.dist_eq]
    exact (T i).strict.mono.dist_pre ..
  cyl Y := by
    rintro _ _ _ ⟨x,hx,dx⟩
    refine ⟨_, h.cyl Y hx, ?_⟩
    have dm : Tendsto (fun i => (T i).mass Y) U.f (𝓝 (S.mass Y)) := h.rank h.top
    simp_rw [dist_cyl]
    simpa using dx.mul dm
  rank := by
    rintro X p y ⟨x,hx,dx⟩
    refine (h.rank hx).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => ?_) dx)
    exact abs_rk_sub_le_rdist ..
  close := by
    rintro _ _ _ _ ⟨x,hx,dx⟩ dy
    exact ⟨x,hx,squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..)
      (zero_add (0:ℝ) ▸ dx.add dy)⟩

def strictly (f : ∀ i, S.Emb (T i)) : S.Junction T where
  rel p x := x = fun i => f i p

/-- From pointwise embeddings. -/
def along (U : UFrame I) (f : ∀ i, S.Emb (T i)) : S.Junction T :=
  (strictly f).saturate U

lemma along_rel (U : UFrame I) (f : ∀ i, S.Emb (T i)) (p : S.pred X) :
    (along U f).rel p (fun i => f i p) :=
  saturate_rel (g := strictly f) rfl

lemma strictly_raw (U : UFrame I) (f : ∀ i, S.Emb (T i)) :
    (strictly f).Raw U where
  lifts p := ⟨_,rfl⟩
  top := funext fun i => (f i).app_top.symm
  bot := funext fun i => (f i).app_bot.symm
  sup := by simp [strictly]
  inf := by simp [strictly]
  map _ := by simp [strictly]
  pre _ := by simp [strictly]
  cyl _ := by simp [strictly]
  rank := by simp [strictly]

lemma valid_along (U : UFrame I) (f : ∀ i, S.Emb (T i)) :
    (along U f).Valid U :=
  (strictly_raw U f).saturate

end OAI.NumberTheory.Langlands.WireSys.Junction

namespace OAI.NumberTheory.Langlands.WireSys.Junction

open Filter Topology

variable {C : Ac} [Tensor C] {I J K : Type}
variable {U : UFrame I} {V : UFrame J} {W : UFrame K}
variable {S : WireSys C} {T : I → WireSys C} {H : J → WireSys C}

def chain (g : S.Junction T) (U : UFrame I) (h : ∀ i, (T i).Junction H) :
    S.Junction H where
  rel p y := ∃ x, g.rel p x ∧ ∀ᶠ i in U.f, (h i).rel (x i) y

def branch (g : S.Junction T) (_b : U.Branch V) (h : ∀ i, (T i).Junction H) :
    S.Junction H :=
  (g.chain U h).saturate V

variable (b : U.Branch V) {g : S.Junction T} {h : ∀ i, (T i).Junction H}
variable {X : C}

lemma rel_branch {p : S.pred X} {x y} (hp : g.rel p x)
    (hx : ∀ᶠ i in U.f, (h i).rel (x i) y) :
    (g.branch b h).rel p y :=
  saturate_rel (g := g.chain U h) ⟨_,hp,hx⟩

lemma lifts_branch (hh : ∀ᶠ i in U.f, (h i).Valid (b.over i))
    (x : ∀ i, (T i).pred X) : ∃ y, ∀ᶠ i in U.f, (h i).rel (x i) y := by
  refine ⟨fun j => (h (b.base j)).lift (x _) j, hh.mono fun i hi => ?_⟩
  apply hi.congr (hi.lift_rel _)
  filter_upwards [b.back i] with j eq
  rw [eq]

lemma Valid.chain (hg : g.Valid U)
    (hh : ∀ᶠ i in U.f, (h i).Valid (b.over i)) :
    (g.chain U h).Raw V where
  lifts p := by
    obtain ⟨x,hx⟩ := hg.lifts p
    obtain ⟨y,hy⟩ := lifts_branch b hh x
    exact ⟨y,x,hx,hy⟩
  top := ⟨_,hg.top,hh.mono fun _ h => h.top⟩
  bot := ⟨_,hg.bot,hh.mono fun _ h => h.bot⟩
  sup := by
    rintro _ _ _ _ _ ⟨x,hx,kx⟩ ⟨y,hy,ky⟩
    refine ⟨_,hg.sup hx hy,?_⟩
    filter_upwards [hh,kx,ky] with _ h using h.sup
  inf := by
    rintro _ _ _ _ _ ⟨x,hx,kx⟩ ⟨y,hy,ky⟩
    refine ⟨_,hg.inf hx hy,?_⟩
    filter_upwards [hh,kx,ky] with _ h using h.inf
  map f := by
    rintro _ _ ⟨x,hx,kx⟩
    exact ⟨_,hg.map f hx,(hh.and kx).mono fun _ h => h.1.map f h.2⟩
  pre f := by
    rintro _ _ ⟨x,hx,kx⟩
    exact ⟨_,hg.pre f hx,(hh.and kx).mono fun _ h => h.1.pre f h.2⟩
  cyl f := by
    rintro _ _ _ ⟨x,hx,kx⟩
    exact ⟨_,hg.cyl f hx,(hh.and kx).mono fun _ h => h.1.cyl f h.2⟩
  rank := by
    rintro _ _ _ ⟨x,hx,kx⟩
    apply tendsto_nhds.mpr
    intro s ho hm
    have hz := hg.rank hx (ho.mem_nhds hm)
    apply b.eventually_iff.mpr
    filter_upwards [hh,kx,hz] with i h k m
    exact h.rank k (ho.mem_nhds m)

lemma Valid.branch (hg : g.Valid U)
    (hh : ∀ᶠ i in U.f, (h i).Valid (b.over i)) :
    (g.branch b h).Valid V :=
  (hg.chain b hh).saturate

lemma Valid.eq_of_lifts {f : S.Junction T} (hg : g.Valid U) (hf : f.Valid U)
    (e : ∀ {X : C} (p : S.pred X), ∃ x, g.rel p x ∧ f.rel p x) : g = f := by
  apply hg.eq_of_le hf
  intro X p x hx
  obtain ⟨y,hy,ky⟩ := e p
  exact hf.close ky (hg.same hy hx)

def _root_.OAI.NumberTheory.Langlands.UFrame.Branch.intoAfter (D : UFrame I) : D.Branch (b.after D) where
  base := b.base
  over := b.over
  back := b.back
  eventually_iff := .rfl

lemma Valid.assoc (c : V.Branch W) {R : K → WireSys C}
    {k : ∀ j, (H j).Junction R} (hg : g.Valid U)
    (hh : ∀ᶠ i in U.f, (h i).Valid (b.over i))
    (hk : ∀ᶠ j in V.f, (k j).Valid (c.over j)) :
    (g.branch b h).branch c k =
      g.branch (b.trans c) (fun i => (h i).branch (c.intoAfter (b.over i)) k) := by
  apply ((hg.branch b hh).branch c hk).eq_of_lifts
  · apply hg.branch
    filter_upwards [hh,b.eventually_iff.mp hk] with i hi ki
    exact hi.branch _ ki
  intro X p
  obtain ⟨x,hx⟩ := hg.lifts p
  obtain ⟨y,hy⟩ := lifts_branch b hh x
  obtain ⟨z,hz⟩ := lifts_branch c hk y
  refine ⟨z,rel_branch c (rel_branch b hx hy) hz, rel_branch _ hx ?_⟩
  filter_upwards [hy, b.eventually_iff.mp hz] with _ hi ki
  exact rel_branch _ hi ki

end OAI.NumberTheory.Langlands.WireSys.Junction
