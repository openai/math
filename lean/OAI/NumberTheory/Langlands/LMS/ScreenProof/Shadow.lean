module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Deck
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Common cone from synchronization

After extending a seed relation by synchronization, pull it to
the subsystem generated on the left. Determination gives the actual
embedding there. Then the two embeddings from that subsystem give a
new relation of correspondence of germs at zero. It's isometric,
and contains also corresponding seeds scaled by any factor.
Thus repeating determination, the entire generated cone embeds.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open Geometry.Langlands Langlands

open Langlands.EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {A B : Row C} {S T U : LMS C}

public structure Span (P : ∀ {A}, S A → Prop) where
  system : LMS C
  f : system.Embedding S
  ranges {A : Row C} {x : S A} : P x → ∃ z : system A, f z = x
  gen : system.Generates (fun z => P (f z))
  cone [S.Cone] (k : ∀ {A : Row C} {x : S A} {t : ℝ}, 0 < t → P x → P (dilate t x)) :
    system.Cone

public class HaveSpan : Prop where
  get {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    (P : ∀ {A}, S A → Prop) : Nonempty (Span P)

lemma Span.pick [RelTheory.{0}] {P : ∀ {A}, S A → Prop} (G : Span P)
    (F : S.Rel T) (hF : F.Isometric)
    (in_dom : ∀ {A} {x : S A}, P x → ∃ y, F.has x y) :
    ∃ g : G.system.Embedding T, ∀ {A} {z : G.system A} {y}, F.has (G.f z) y → g z = y := by
  let H : G.system.Rel T :=
    { has := fun z y => F.has (G.f z) y
      zero := by intro A; rw [G.f.map_zero]; apply F.zero
      act := by intro _ _ _ _ h e; rw [G.f.map_act]; exact F.act h e
      shift := by intro _ _ _ h t; rw [G.f.map_shift]; exact F.shift h t
      sum := by intro _ _ _ _ _ _ h k s; rw [G.f.map_sum]; exact F.sum h k s
      mul := by intro _ _ _ _ _ _ h k; rw [G.f.map_mul]; exact F.mul h k }
  exact (RelTheory.embedding H
    (fun _ x x' _ _ h k => (G.f.dist_map x x').symm.trans (hF h k))
    (fun K k => G.gen K (fun _ _ hz => k (in_dom hz)))).exists

section
variable [S.Cone] [T.Cone] (f : U.Embedding S) (g : U.Embedding T)

def shadows : S.Rel T where
  has x y := ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z, f z = dilate t x ∧ g z = dilate t y
  zero A := .of_forall fun _ => ⟨0, (f.map_zero A).trans (dilate_zero _).symm,
    (g.map_zero A).trans (dilate_zero _).symm⟩
  act h e := by
    filter_upwards [h] with t ⟨z, h₁, h₂⟩
    use U.act e z
    rw [f.map_act, h₁, g.map_act, h₂, S.act_dilate, T.act_dilate]
    exact ⟨rfl, rfl⟩
  shift h a := by
    filter_upwards [h, self_mem_nhdsWithin] with t ⟨z, h₁, h₂⟩ ht
    have p : 0 ≤ t := le_of_lt ht
    refine ⟨shift z (t*a), ?_⟩
    rw [f.map_shift, h₁, g.map_shift, h₂, dilate_shift _ p, dilate_shift _ p]
    exact ⟨rfl, rfl⟩
  sum h k s := by
    filter_upwards [h,k] with t ⟨z, h₁, h₂⟩ ⟨w, k₁, k₂⟩
    use U.sum s z w
    rw [f.map_sum, h₁, k₁, g.map_sum, h₂, k₂, S.sum_dilate, T.sum_dilate]
    exact ⟨rfl, rfl⟩
  mul h k := by
    filter_upwards [h,k] with t ⟨z, h₁, h₂⟩ ⟨w, k₁, k₂⟩
    use U.mul z w
    rw [f.map_mul, h₁, k₁, g.map_mul, h₂, k₂, S.mul_dilate, T.mul_dilate]
    exact ⟨rfl, rfl⟩

lemma fixed_angle : (shadows f g).Isometric := by
  intro A x y a b h k
  dsimp only [shadows] at h k
  obtain ⟨t, ⟨z, h₁, h₂⟩, ⟨w, k₁, k₂⟩, ht⟩ :=
    (h.and (k.and self_mem_nhdsWithin)).exists
  change 0 < t at ht
  apply mul_left_cancel₀ ht.ne'
  rw [← dist_dilate _ _ ht.le, ← dist_dilate _ _ ht.le,
    ← h₁, ← k₁, ← h₂, ← k₂, f.dist_map, g.dist_map]

lemma cast_shadow {r : ℝ} (hr : 0 < r) (z : U A) :
    (shadows f g).has (dilate r (f z)) (dilate r (g z)) := by
  filter_upwards [Ioc_mem_nhdsGT (one_div_pos.mpr hr)] with t ht
  have lo := mul_nonneg ht.1.le hr.le
  have hi := (le_div_iff₀ hr).mp ht.2
  have fi := Isometry.of_dist_eq (f.dist_map (A := A))
  have gi := Isometry.of_dist_eq (g.dist_map (A := A))
  use interp 0 z (t*r)
  rw [fi.interp, gi.interp, f.map_zero, g.map_zero,
    interp_zero_left _ lo hi, interp_zero_left _ lo hi,
    dilate_dilate _ ht.1.le hr.le, dilate_dilate _ ht.1.le hr.le]
  exact ⟨rfl, rfl⟩

end

namespace Fleet.Deck

variable {I : Type} {n : I → ℝ} {L : RefSite I → LMS C} {F : Fleet L}
  (q : F.Deck n) (p : RefSite I)

def seed (x : (F .gen).space A) (y : (F p).space A) : Prop :=
  ∃ (w : F.Token A) (c : ℝ), q.cap w c ∧ x = w .gen ∧ y = w p

lemma sync [JTheory.{0}] :
    Synchronized (F .gen).space (F p).space (q.seed p) where
  test m := ⟨_, _, q.split m, rfl, rfl⟩
  tensor := by
    rintro _ _ _ _ _ _ ⟨_, _, h, rfl, rfl⟩ ⟨_, _, k, rfl, rfl⟩
    exact ⟨_, _, q.mul h k, rfl, rfl⟩
  fst := by rintro _ _ _ ⟨_, _, h, rfl, rfl⟩; exact q.det h _
  snd := by rintro _ _ _ ⟨_, _, h, rfl, rfl⟩; exact q.det h _
  eq := by
    rintro _ _ _ ⟨_, _, h, rfl, rfl⟩ m
    cases p with
    | gen => rfl
    | loc i => exact (q.budget h).align m i (q.pos i)

def star (x : (F .gen).space A) : Prop :=
  ∃ (w : F.Token A) (c : ℝ), q.cap w c ∧ x = w .gen

def scaled (x : (F .gen).space A) : Prop :=
  ∃ (w : F.Token A) (c : ℝ), q.cap w c ∧ ∃ r : ℝ, 0 < r ∧ x = dilate r (w .gen)

lemma scaled_dilate {x : (F .gen).space A} {t : ℝ} (ht : 0 < t)
    (hx : q.scaled x) : q.scaled (dilate t x) := by
  obtain ⟨_, _, h, _, hr, rfl⟩ := hx
  exact ⟨_, _, h, _, mul_pos ht hr, dilate_dilate _ ht.le hr.le⟩

variable [JTheory.{0}] [HaveSync.{0}] [RelTheory.{0}] [HaveSpan]

lemma image (G : Span (q.scaled)) :
    ∃ e : G.system.Embedding (F p).space,
      ∀ {A} {x : F.Token A} {c} {z : G.system A},
        q.cap x c → G.f z = x .gen → e z = x p := by
  obtain ⟨R, hR, inR⟩ := HaveSync.extend (q.sync p)
  obtain ⟨D⟩ := HaveSpan.get q.star
  obtain ⟨g, hg⟩ := D.pick R hR (by
    rintro _ _ ⟨x, _, h, rfl⟩
    exact ⟨_, inR ⟨x, _, h, rfl, rfl⟩⟩)
  have scaled {A} {x : F.Token A} {c} (h : q.cap x c)
      {r : ℝ} (hr : 0 < r) :
      (shadows D.f g).has (dilate r (x .gen)) (dilate r (x p)) := by
    obtain ⟨z, hz⟩ := D.ranges ⟨x, _, h, rfl⟩
    rw [← hg (inR ⟨x, _, h, hz, rfl⟩), ← hz]
    exact cast_shadow _ _ hr z
  obtain ⟨e, he⟩ := G.pick _ (fixed_angle D.f g) (by
    rintro _ _ ⟨_, _, h, _, hr, rfl⟩
    exact ⟨_, scaled h hr⟩)
  use e
  intro A x c z h hz
  apply he
  rw [hz]
  simpa only [one_dilate] using scaled h zero_lt_one

end Fleet.Deck

public theorem syncHull [JTheory.{0}] [HaveSync.{0}] [RelTheory.{0}] [HaveSpan] :
    SyncHull where
  get q := by
    obtain ⟨G⟩ := HaveSpan.get q.scaled
    choose e he using fun p => q.image p G
    refine ⟨G.system, G.cone q.scaled_dilate, e, ?_⟩
    intro A x c h
    obtain ⟨z, hz⟩ := G.ranges ⟨x, _, h, _, zero_lt_one, (one_dilate _).symm⟩
    exact ⟨z, fun p => he p h hz⟩

end OAI.NumberTheory.Langlands.LMS.ScreenProof
