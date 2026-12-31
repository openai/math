module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Tape
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.Names
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Pad
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ChartLaw

/-!
# Ultrafleets of windows and readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set UL Filter Topology

variable {D : Type} {B : Book D}

/-- Tests available through prefix m. -/
structure Tag (B : Book D) (m : ℕ) where
  k : B.K
  scale : ℝ
  early : (B.stage k).val < m
  nonneg : 0 ≤ scale

variable {m n : ℕ}

def Tag.cast (h : m ≤ n) (t : Tag B m) : Tag B n :=
  {t with early := lt_of_lt_of_le t.early h}

def Tag.val (t : Tag B m) (f : B.K → B.space → ℝ) : B.space → ℝ :=
  t.scale • f t.k

/-- Windows and actors through a prefix. -/
structure Fleet (B : Book D) (lev : ℕ) where
  N : Type
  u : Ultrafilter N
  L : N → Type
  [lat : ∀ i, Lattice (L i)]
  [rank : ∀ i, Ranked (L i)]
  [win : ∀ i, Window (L i)]
  act : ∀ i, Tag B lev → Clip (L i)
  st : ∀ i t, (act i t).Stationary
  comm : ∀ i t s, Commute (act i t) (act i s)

attribute [instance] Fleet.lat Fleet.rank Fleet.win

namespace Fleet


abbrev Pos (F : Fleet B m) := ∀ i, F.L i

abbrev Port (F : Fleet B m) (x : F.Pos) := Chart (base F.u x) B.mean

abbrev action (F : Fleet B m) (x : F.Pos) (t : Tag B m) :=
  clip F.u x (fun i => F.act i t)

def joint (F : Fleet B m) (l : List (Tag B m)) (i : F.N) : Clip (F.L i) :=
  (l.map (F.act i)).prod

def sum (f : B.K → B.space → ℝ) (l : List (Tag B m)) :=
  (l.map (fun t => t.val f)).sum

variable {F : Fleet B m} {x y : F.Pos} {f g : B.K → B.space → ℝ}

/-- A fleet quote. -/
def Quotes (F : Fleet B m) (x : F.Pos) (f : B.K → B.space → ℝ) :=
  ∃ C : F.Port x, ∀ t, Reads C (F.action x t) (t.val f)

theorem joint_stationary (F : Fleet B m) (l : List (Tag B m)) (i : F.N) :
    (F.joint l i).Stationary := by
  induction l with
  | nil => exact Clip.stationary_one
  | cons t _ ih => exact (F.st i t).mul ih

theorem joint_clip (l : List (Tag B m)) :
    clip F.u x (F.joint l) = (l.map (F.action x)).prod := by
  induction l with
  | nil => exact clip_one
  | cons t l ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    exact clip_mul ..

theorem reads_joint {C : F.Port x} (h : ∀ t, Reads C (F.action x t) (t.val f))
    (l : List (Tag B m)) :
    Reads C (clip F.u x (F.joint l)) (sum f l) :=
  joint_clip l ▸ Reads.list h l

theorem Quotes.limit (h : F.Quotes x f) (l) (c : ℝ) :
    Tendsto (fun i => (F.joint l i).pay (x i) c) F.u
      (𝓝 (B.mean.expect (fun w => max (c - sum f l w) 0))) := by
  obtain ⟨_,r⟩ := h
  rw [← (reads_joint r l).pay]
  exact (obs_base ..).pay ..

theorem quotes_of_limit (cf : ∀ t : Tag B m, Continuous (t.val f))
    (h : ∀ l c, Tendsto (fun i => (F.joint l i).pay (x i) c) F.u
      (𝓝 (B.mean.expect (fun w => max (c - sum f l w) 0)))) :
    F.Quotes x f := by
  refine Recorded.chart ⟨cf, ?_⟩ B.full (fun t => UL.stationary (fun i => F.st i t)) ?_
  · intro l c
    rw [← joint_clip]
    exact tendsto_nhds_unique ((obs_base ..).pay ..) (h l c)
  · intro t s
    unfold Commute SemiconjBy action
    rw [← clip_mul,← clip_mul]
    exact congrArg _ (funext fun i => F.comm i _ _)


theorem Quotes.change (h : F.Quotes x f) (k : Approx F.u x y) : F.Quotes y f := by
  have cf := fun t => (h.choose_spec t).continuous
  refine quotes_of_limit cf fun l c => ?_
  have e : Approx F.u (fun i => roll c (x i)) (fun i => roll c (y i)) :=
    ⟨k.1.rolls _, k.2.rolls _⟩
  exact e.cross k (h.limit l c)

theorem Quotes.congr (h : F.Quotes x f) (k : ∀ i, (B.stage i).val < m → f i = g i) :
    F.Quotes x g := by
  obtain ⟨C,r⟩ := h
  refine ⟨C, fun t => ?_⟩
  rw [Tag.val, ← k _ t.early]
  exact r _

/-- Padding to an extension fleet (also along a finer ultrafilter). -/
structure Wire (F : Fleet B m) (G : Fleet B n) where
  le : m ≤ n
  atIx : G.N → F.N
  tendsto : Tendsto atIx G.u F.u
  pad : ∀ i, Pad (F.L (atIx i)) (G.L i)
  links (i t) : (pad i).Links (F.act (atIx i) t) (G.act i (t.cast le))

namespace Wire

variable {G : Fleet B n} {r : ℕ} {H : Fleet B r}

def apply (W : Wire F G) (x : F.Pos) : G.Pos :=
  fun i => (W.pad i).map (x (W.atIx i))

def refl (F : Fleet B m) : Wire F F :=
  ⟨le_rfl, id, tendsto_id, fun _ => Pad.refl, fun _ _ => Pad.Links.refl⟩

def trans (V : Wire F G) (W : Wire G H) : Wire F H where
  le := V.le.trans W.le
  atIx := V.atIx ∘ W.atIx

  tendsto := V.tendsto.comp W.tendsto
  pad i := (V.pad (W.atIx i)).trans (W.pad i)
  links i t := (V.links _ t).trans (W.links i _)

theorem gaps (W : Wire F G) {c}
    (h : Tendsto (fun i => gap (x i) (y i)) F.u (𝓝 c)) :
    Tendsto (fun i => gap (W.apply x i) (W.apply y i)) G.u (𝓝 c) :=
  (h.comp W.tendsto).congr fun i => ((W.pad i).gaps ..).symm

theorem approx (W : Wire F G) (h : Approx F.u x y) :
    Approx G.u (W.apply x) (W.apply y) := ⟨W.gaps h.1, W.gaps h.2⟩

theorem roll (W : Wire F G) (x : F.Pos) (c : ℝ) :
    W.apply (fun i => roll c (x i)) = fun i => roll c (W.apply x i) :=
  funext fun _ => Pad.rolls ..

end Wire
end Fleet
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
