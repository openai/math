/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Lift
public import OAI.NumberTheory.RankCircuits.Por.Determine
public import OAI.NumberTheory.RankCircuits.Lens.Eye

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

/-- Shared parameters. Directions v may be tested by any token `k`
with `dir k = v`. Centre token `o`. Unit length `m`, coarser
precision `g`. -/
structure Board (G : Scale) where
  g : Scale
  gap : g < G
  m : G.R
  size : 0 < m ∧ m ≼ₐ[G.res g.v] 1 ∧ 1 ≼ₐ[G.res g.v] m
  K : Type
  dir : K → Phase
  onto : Function.Surjective dir
  o : K
  dir_o : dir o = 0

namespace Board
variable (P : Board G)

/-- Precision index in G.R. -/
@[trop_unfold] def prec := G.res P.g.v

@[trop_unfold] def Sized (X : C.Obj) : Prop := P.m ≼ X.dim ∧ X.dim ≼ P.m

@[trop_trigger Board.m] lemma m_size :
    0 < P.m ∧ P.m ≼ₐ[P.prec] 1 ∧ 1 ≼ₐ[P.prec] P.m := P.size

lemma volume (s : P.Sized X) : X.volumeUnit = X.dim := by
  apply X.volumeUnit_eq
  rtrop [P.gap,X.dim_nonneg,P.size]

end Board

variable {P : Board G}

structure Body (P : Board G) (X : C.Obj) where
  size : P.Sized X
  run : P.K → X.Flag
  fit (k) : (run k).Fits P.g
  length (k t) : ((run k).cut t).dim = ((run P.o).cut t).dim


namespace Body
variable (b : Body P X)

/-- Centre flag. -/
abbrev base : X.Flag := b.run P.o

include b in
lemma volume : X.volumeUnit = X.dim := P.volume b.size

def focus : Focus X.unitView := ⟨b.base.unitPt,X.mass_volView le_rfl b.volume⟩

lemma tr_run (k) : (b.run k).tr = b.base.tr := by
  layer t; rw [b.length]

lemma tangent_zero : (0:b.focus.Tang).Seen b.base.unitPt :=
  Focus.Tang.seen_zero b.focus

def Plays (A : Plane b.focus.Tang) : Prop :=
  ∀ k, (A.base (P.dir k)).Seen (b.run k).unitPt

def Ready : Prop := ∃ A, b.Plays A

open Classical in
def car (h : b.Ready) : Car X := ⟨b.focus, h.choose⟩

open Classical in
def law : Measure Phase := if h : b.Ready then (b.car h).law else 0

lemma law_eq (h : b.Ready) : b.law = (b.car h).law := by rw [law,dite_eq_left h]
lemma prob (h : b.Ready) : IsProbabilityMeasure b.law := by rw [b.law_eq h]; infer_instance

/-- Standard mass wrt unit. -/
def mass (_ : Body P X) := sts (X.dim / P.m)
def mean (f : Label) := ∫ z, f z ∂b.law
def price (f : Label) := b.mass * b.mean f

lemma mass_st : HasSt (X.dim / P.m) b.mass :=
  has_sts (by trop [b.size])

lemma mass_pos : 0 < b.mass :=
  (HasSt.zero.lt b.mass_st).mpr (by trop [b.size,X.dim_nonneg])

lemma mean_nn {f} (p : 0 ≤ f) : 0 ≤ b.mean f := integral_nonneg p
lemma price_nn {f} (p : 0 ≤ f) : 0 ≤ b.price f := mul_nonneg b.mass_pos.le (b.mean_nn p)
lemma price_neg (f) : b.price (-f) = -b.price f := by simp [price,mean,integral_neg]

variable (h : b.Ready)

abbrev plane : Plane b.focus.Tang := (b.car h).plane

lemma plays : b.Plays (b.plane h) := h.choose_spec

lemma plane_eq {A : Plane b.focus.Tang} (p : b.Plays A) : b.plane h = A := by
  have e : (b.plane h).base = A.base := by
    funext v
    obtain ⟨k,rfl⟩ := P.onto v
    exact (b.plays h k).unique (p k)
  generalize b.plane h = B at *
  cases A; cases B; congr

lemma mean_eq {f} (p : PL f) : b.mean f = tr ((b.plane h).render f) := by
  rw [mean,b.law_eq h]; exact ((b.plane h).mean p).val

lemma motion (k) : (b.car h).Seen (lin (P.dir k)) (b.run k) :=
  ((b.car h).seen_lin ..).mpr (b.plays h k)

lemma base_seen : (b.car h).Seen 0 b.base :=
  ((b.car h).seen_zero _).mpr b.tangent_zero

lemma trace {f A} (a : (b.car h).Seen f A) :
    HasSt (A.ntr - b.base.ntr) (b.mean f) := by
  rw [b.mean_eq h a.pl]
  exact a.seen.tr


lemma price_raw {f A B} (a : (b.car h).Seen f A) (s : (b.car h).Seen 0 B) :
    HasSt ((A.tr - B.tr)/P.m) (b.price f) := by
  have q := a.ntr s
  simp only [Pi.zero_apply,sub_zero,← b.law_eq h] at q
  rw [show (A.tr - B.tr)/P.m = X.dim / P.m * (A.ntr - B.ntr) by
    rw [Flag.ntr_eq,Flag.ntr_eq,← b.volume]
    field_simp [X.volumeUnit_pos.ne']]
  exact b.mass_st.mul q

include h in
lemma mean_lin (v) : b.mean (lin v) = 0 := by
  obtain ⟨k,rfl⟩ := P.onto v
  have t := b.trace h (b.motion h k)
  rw [Flag.ntr_eq, b.tr_run k, Flag.ntr_eq, sub_self] at t
  exact t.unique HasSt.zero

lemma direction (v) : tr ((b.plane h).base v) = 0 := by
  rw [← render_lin,← b.mean_eq h (pl_lin _), b.mean_lin h]


inductive Generated : X.Sub → Prop
  | cut (k t) : Generated ((b.run k).cut t)
  | sup {U V} : Generated U → Generated V → Generated (U ⊔ V)
  | inf {U V} : Generated U → Generated V → Generated (U ⊓ V)

lemma witness {f} (p : PL f) :
    ∃ A, (b.car h).Seen f A ∧ A.Fits P.g ∧ ∀ t, b.Generated (A.cut t) := by
  induction p with
  | aff i j t =>
    obtain ⟨k,r⟩ := P.onto (i,j)
    have a := (b.motion h k).shift t
    rw [r] at a
    exact ⟨_,a,(b.fit k).shift (by trop),fun u => by rw [Flag.cut_shift]; exact .cut ..⟩
  | sup _ _ i j =>
    obtain ⟨_,a,c,g⟩ := i
    obtain ⟨_,d,e,j⟩ := j
    exact ⟨_,a.sup d,c.sup e,fun u => (g u).sup (j u)⟩
  | inf _ _ i j =>
    obtain ⟨_,a,c,g⟩ := i
    obtain ⟨_,d,e,j⟩ := j
    exact ⟨_,a.inf d,c.inf e,fun u => (g u).inf (j u)⟩

lemma witness_nn {f} (p : PL f) (n : 0 ≤ f) :
    ∃ A, (b.car h).Seen f A ∧ b.base ≤ A ∧ A.Fits P.g ∧ ∀ t, b.Generated (A.cut t) := by
  obtain ⟨A,a,c,g⟩ := b.witness h p
  exact ⟨_,(a.sup (b.base_seen h)).of_ae p (.of_forall fun z => max_eq_left (n z)),
    le_sup_right,c.sup (b.fit _),fun u => (g u).sup (.cut ..)⟩

lemma same_law (d : Body P Y) (hb : b.Ready) (hd : d.Ready)
    (e : ∀ f, PL f → 0 ≤ f → b.mean f ≤ d.mean f) :
    b.law = d.law := by
  have := b.prob hb
  have := d.prob hd
  exact determine _ _ (fun f p n => e f p (fun z => (n z).1))

/-- Speed: normalized squared distance from centre. -/
def speed (k : P.K) : G.R := ((b.run k).nd b.base)^2

/-- Energy: raw squared distance from centre per unit. -/
def energy (k : P.K) : G.R := ((b.run k).d b.base)^2 / P.m

lemma energy_eq (k) : b.energy k = X.dim / P.m * b.speed k := by
  rw [energy,speed,Flag.nd_sq,← b.volume]
  field_simp [X.volumeUnit_pos.ne']

lemma speed_nn (k) : 0 ≤ b.speed k := sq_nonneg _
lemma energy_nn (k) : 0 ≤ b.energy k := div_nonneg (sq_nonneg _) P.size.1.le

include h in
lemma speed_st (k) : HasSt (b.speed k) (∫ z, (lin (P.dir k) z)^2 ∂b.law) := by
  simpa only [speed,b.law_eq h,Pi.zero_apply,sub_zero] using (b.motion h k).nd_sq (b.base_seen h)

lemma energy_st {k s} (v : HasSt (b.speed k) s) :
    HasSt (b.energy k) (b.mass * s) := by rw [energy_eq]; exact b.mass_st.mul v
