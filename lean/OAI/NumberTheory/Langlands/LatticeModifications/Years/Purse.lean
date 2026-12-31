module

public import OAI.NumberTheory.Langlands.LatticeModifications.Years.Dispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Years.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Era.Eligible.BoxSeason
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice

/-!
# Funding a year from stalls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

variable {E : Era r.v Z J} {V : UFrame J} {ω : ℝ}

structure Trip (T : BoxTent S) (X : Role U r) (P : Reserve) (E : Era r.v Z J)
    (V : UFrame J) (ω : ℝ) where
  B : ℕ → ℝ
  n : J → ℕ → ℕ
  shelter : E.Shelter T U r.v0.tariff B n V
  frame : E.Framed V ω
  eligible : E.Eligible r U V B P X.A
  plain : X.t = []

namespace Trip

variable {T : BoxTent S} {X : Role U r} {P : Reserve}
  (t : Trip T X P E V ω)

abbrev nn (E : Era r.v Z J) (j) (c : E.depot.racks j) := (E.batch j).stand c

def Good j c :=
  T.Permit U r.v0.tariff t.B (t.n j) (nn E j c) ∧ X.Stall (nn E j c) ∧ (nn E j c).cone = E.cone

lemma good : ∀ᶠ j in V.f, ∀ c, t.Good j c := by
  filter_upwards [t.shelter.permit,t.eligible.staff,t.frame.common] with j p s f c
  refine ⟨p c, ⟨?_,(p c).good,s c⟩, f c⟩
  rw [Role.active,t.plain]
  exact fun h => (h rfl).elim

structure Ticket (t : Trip T X P E V ω) where
  j : J
  c : E.depot.racks j
  good : t.Good j c

def pass {z : Glass.Depth S Z} (h : Path X z) :
    Passport T t.B P (comap (fun i : t.Ticket => i.j) V.f) X Z where
  plain := t.plain
  slots := t.eligible.slots
  accepted k := t.eligible.accepts k k.2
  z := z
  path := h
  R i := E.R i.j
  pos i := E.R_pos i.j
  N i := nn E i.j i.c
  n i := t.n i.j
  stall i := i.good.2.1
  faint i := i.good.1.faint
  deep k δ h := by
    let prop j := (δ (t.n j k))⁻¹ ≤ E.R j ∧
      ∀ c, ‖((nn E j c).atSlot k).base‖ ≤ δ (t.n j k) * E.R j
    exact ⟨{j | prop j},t.shelter.deep k δ h,fun i hi => ⟨hi.1,hi.2 i.c⟩⟩

def mass (X : Role U r) (E : Era r.v Z J) j c :=
  X.amount (nn E j c) / E.R j ^ dim S Z

lemma total (t : Trip T X P E V ω) :
    Tendsto (fun j => ∑ c, mass X E j c) V.f (𝓝 (X.rate * ω)) := by
  apply (t.frame.limit.const_mul X.rate).congr
  intro j
  unfold mass Role.amount
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rfl

lemma path_mem (t : Trip T X P E V ω) (hp : 0 < X.rate * ω)
    {z : Glass.Depth S Z} (h : Path X z) : z ∈ E.cone := by
  obtain ⟨j,hj,e⟩ := (t.good.and (t.total.eventually (lt_mem_nhds hp))).exists
  cases isEmpty_or_nonempty (E.depot.racks j) with
  | inl _ =>
    change 0 < ∑ c, mass X E j c at e
    simp at e
  | inr a =>
    let c := a.some
    exact (hj c).2.2 ▸ h.mem (hj c).2.1

variable {v : Viewport U}

def tax (G : Backbeat v) (E : Era r.v Z J) j c :=
  G.overhead (nn E j c) / E.R j

lemma free (t : Trip T X P E V ω) (G : Backbeat v) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in V.f, ∀ c, tax G E j c ≤ ε := by
  have ha : 0 < G.speed + 1 := by linarith [G.nonneg]
  filter_upwards [t.frame.base _ (div_pos he ha)] with j h c
  apply (div_le_iff₀ (E.R_pos j)).mpr
  calc
    _ ≤ ‖fun k => ((nn E j c).atSlot k).base‖ * (G.speed+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ ≤ (ε / (G.speed+1) * E.R j) * (G.speed+1) := by
      gcongr
      exact (pi_norm_le_iff_of_nonneg (mul_pos (div_pos he ha) (E.R_pos j)).le).mpr (h c)
    _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ ha.ne']

end Trip

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  [U.CI]
variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}

variable {T : BoxTent S}

open Lucent Trip

structure Funded (T : BoxTent S) (b : Audio f C P v) (r : Station I l y)
    extends Dispatch T b r where
  beat : Backbeat v
  admits {Z : Finset ℕ} {X : Role U r} {N : Stand r.v Z} (s : X.Stall N) (h : X.t = []) :
    Admits v N.cone X.factor (X.aerial b) (X.board b N) (X.amount N) 10 (beat.overhead N)

namespace Funded

def pages (X : Role U r) (b : Audio f C P v) (E : Era r.v Z J) j c (s : Tint)
    (z : Glass.Depth S Z) :=
  X.board b (nn E j c) s (E.R j • z)

lemma anchor (D : Funded T b r) (t : Trip T X P E V ω)
    {z : Glass.Depth S Z} (p : Path X z) {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ j in V.f, ∀ c,
      mass X E j c * simplexCall z h - ε * mass X E j c ≤ rk (pages X b E j c 0 z h) := by
  let W := t.pass p
  obtain ⟨s,hs,lim⟩ := D.hears W hh ε he
  filter_upwards [hs,t.good] with j hj g c
  let i : t.Ticket := ⟨j,c,g c⟩
  have a := @lim i hj
  change (W.song i).tune _ - (D.note W i).tune _ ≤ _ at a
  rw [W.tune, Dispatch.note, Role.tune] at a
  exact sub_le_comm.mp a

lemma money [PriceAPI.{u}] (D : Funded T b r) (t : Trip T X P E V ω) :
    EraMoney v V E.depot E.cone X.factor (X.aerial b) (pages X b E)
      (mass X E) (tax D.beat E) 10 (X.rate * ω) where
  mag_ge := by norm_num
  admits := by
    filter_upwards [t.good] with j g c
    rw [← (g c).2.2]
    exact PriceAPI.scale (nn E j c).goodCone (D.admits (g c).2.1 t.plain) (E.R_pos j)
  free _ := t.free D.beat
  total := t.total
  anchor hp := by
    obtain ⟨z,p⟩ := path_exists t.eligible.slots
    exact ⟨z,t.path_mem hp p,fun _ hh _ he => D.anchor t p hh he⟩

end Funded

end OAI.NumberTheory.Langlands.LatticeModifications.Years
