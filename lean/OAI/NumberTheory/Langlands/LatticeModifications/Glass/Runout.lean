module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Codes

/-!
# Runout on the total code array
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Station Plinth
open scoped Classical

variable {k : ℕ} {A : Badges} {a : Badge}
  {N : Plinth r.v k} {G : N.Grille} {β : I → ℝ} {z : S.clock.Osc → ℝ}

def stake (r : Station I l y) (a : Badge) (i : I) :=
  r.sideMass i a / ∏ j, stride r a i j

lemma Tempo.stake_pos (w : Tempo r U N A a) (i) : 0 < stake r a i :=
  div_pos (r.sideMass_pos ..) (Finset.prod_pos (fun _ _ => w.stride_pos ..))

namespace Kiosk

variable (T : Kiosk U A a G β z)

abbrev Arch (i) := Fin (T.net.n i)
abbrev Labels (q : Teeth S I) (i) := T.Arch i × Code q i

def ghosts (i) : Finset (T.Arch i) :=
  Finset.univ.filter (fun j => T.net.label i j ∉ N.addresses i)

def dust (q : Teeth S I) (i) : Finset (T.Labels q i) :=
  T.ghosts i ×ˢ Finset.univ

variable {q : Teeth S I}

abbrev token {i} (j : T.Labels q i) : Pass N i :=
  T.pass i j.1 (digits j.2)

lemma real {i} (j : T.Labels q i) (h : j ∉ T.dust q i) : (T.token j).real := by
  unfold Pass.real
  rw [T.lab]
  simpa [dust, ghosts] using h

lemma few : Tendsto (fun i => (T.ghosts i).card * r.sideMass i a) U.f (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ hp => .of_forall (fun i => hp.trans_le
    (mul_nonneg (Nat.cast_nonneg _) (r.sideMass_pos i a).le)), fun c cp => ?_⟩
  filter_upwards [T.net.counts a T.fast.1 _ (half_pos cp)] with i hi
  let w : Fin (r.mixes i a a) := ⟨0, r.mixes_pos ..⟩
  have : Subsingleton (Fin (r.mixes i a a)) := by rw [r.mixes_self]; infer_instance
  simpa only [ghosts, show ∀ j, T.net.branch i a j = w from fun _ => Subsingleton.elim .., true_and]
    using (hi w).2.trans_lt (half_lt_self cp)

variable {c : ℝ}

lemma count (hq : GoodTeeth r U a q c) :
    Tendsto (fun i => Fintype.card (T.Labels q i) * stake r a i) U.f
      (𝓝 (N.area * c ^ Fintype.card S.clock.Osc)) := by
  refine (T.net.count.mul hq.card).congr (fun i => ?_)
  simp only [Labels, Arch, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, stake]
  ring

lemma lapse (hq : GoodTeeth r U a q c) :
    Tendsto (fun i => (T.dust q i).card * stake r a i) U.f (𝓝 0) := by
  have h := T.few.mul hq.card
  rw [zero_mul] at h
  refine h.congr (fun i => ?_)
  simp only [dust, Finset.card_product, Finset.card_univ, Nat.cast_mul, stake]
  ring

end Kiosk

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
