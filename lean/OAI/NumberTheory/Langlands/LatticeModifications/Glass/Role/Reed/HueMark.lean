module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger

/-!
# Dunked rank of a head
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

variable {L : Reed X b a N D n} {i : I} {m : Pass N i}

def Mark.pose (p : L.Mark m) : X.sites i := m.sock L.play p.x p.c
def Mark.color (p : L.Mark m) : Tint := Pi.single a (p.key : ℝ)

lemma court (L : Reed X b a N D n) :
    ∃ q, On N U n fun i m => ∀ p : L.Mark m, r.Court X.A q i p.pose := by
  obtain ⟨q, h⟩ := Station.court_of_tier L.race.flight L.ok n
  refine ⟨q, ?_⟩
  filter_upwards [h] with i hi m hm p
  have root : p.x ∈ m.band 0 :=
    m.anti (L.race.ray_nonneg (v.width_pos i) D.pay_pos.le) p.pays
  exact hi _ (Pass.tier L.play hm root _) (cube_rim p.site)

def Mark.loadWith (p : L.Mark m) (shade : Tint) (s : ℝ) : X.Tile b i :=
  genTail (v.W i) (v.width i * D.P - s)
    ((X.play b shade).cut i p.pose)

def Mark.load (p : L.Mark m) (t s : ℝ) : X.Tile b i :=
  p.loadWith (p.color + cheap a t) s

lemma Mark.dunk_item (p : L.Mark m) (wide : v.width i * D.P ≤ v.W i)
    (t s) (hs : 0 ≤ s) :
    dunk s (p.item t) = p.load t s := by
  unfold Mark.item bead hot
  rw [add_comm (cheap _ _)]
  exact dunk_gen wide hs _

lemma dunk_list (s : Finset (L.Mark m))
    (wide : v.width i * D.P ≤ v.W i)
    (t u) (hu : 0 ≤ u) :
    dunk u (s.sup (Mark.item t)) = Finset.univ.sup fun j : ↥s => j.1.load t u := by
  simp_rw [← Mark.dunk_item _ wide _ _ hu]
  apply eq_of_forall_ge_iff
  intro x
  simp [dunk, Finset.sup_le_iff, Mor.push_le_iff]

lemma tinted (L : Reed X b a N D n) (t) {ε : ℝ} (he : 0 < ε) :
    On N U n fun i m => ∀ (s : Finset (L.Mark m)) (u : ℝ), 0 ≤ u →
      |rk (dunk u (s.sup (Mark.item t))) -
          X.factor (cheap a t) * rk (dunk u (s.sup (Mark.item 0)))| ≤
        ε * (v.width i * D.P) * s.card * X.cent b i := by
  obtain ⟨q, court⟩ := L.court
  obtain ⟨k, hk⟩ := Set.finite_range (fun g : D.Key => |g.val|) |>.bddAbove
  filter_upwards [v.wide D.P, court, L.hues.raw q (max k |t|) he]
    with i wide court hi m hm s u hu
  have col (p : L.Mark m) : ∀ j ∈ X.A, |p.color j| ≤ max k |t| := by
    rw [L.atom]
    intro j hj
    rw [Mark.color, Finset.mem_singleton.mp hj, Pi.single_eq_same]
    exact (hk ⟨_, rfl⟩).trans (le_max_left ..)
  have tip : ∀ j ∈ X.A, |cheap a t j| ≤ max k |t| := by
    rw [L.atom]
    intro j hj
    rw [cheap, Finset.mem_singleton.mp hj, Pi.single_eq_same]
    exact le_max_right ..
  have z := hi (fun j : ↥s => j.val.pose) (fun _ => court m hm _)
    (fun j => j.val.color) (fun _ => col _) _ tip (v.W i)
    (mul_nonneg (v.width_pos i).le D.Ppos.le)
    (fun _ => v.width i * D.P - u) (fun _ => sub_le_self _ hu)
  rw [dunk_list _ wide _ _ hu, dunk_list _ wide _ _ hu]
  rw [Fintype.card_coe] at z
  simp only [Mark.load, show cheap a 0 = 0 from Pi.single_zero _, add_zero]
  exact z

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed
