module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterSpectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Mixer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingTender

/-!
# Spectrum sampling and cost transfer

Split suffices to test uniform boundedness: if there are masks
available, some pick attains a maximum on an ultrafilter-large set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology

abbrev bpFuse (J : Type) [Finite J] (C : Ac.{0}) [Abel C] :
    Fuse (fun _ : J => C) C :=
  letI := Fintype.ofFinite J
  (Mixer.id J C).fuse

namespace bpFuse

variable {J : Type} [Finite J] {C : Ac.{0}} [Abel C] {X Y : J → C}

theorem cut (U : ∀ j, Sb (X j)) :
    ((bpFuse J C).link X).Cut U (Sb.prodPi U) := by
  let := Fintype.ofFinite J
  have e := (Mixer.id J C).cut U
  change (bpFuse J C).cut U = Sb.prodPi (fun j => (AF.id _).sub (U j)) at e
  simpa [e] using (bpFuse J C).cut_cut U

theorem arrow (f : ∀ j, Mor (X j) (Y j)) :
    ((bpFuse J C).link X).Arrow ((bpFuse J C).link Y) f (bipro.map f) :=
  (bpFuse J C).arrow_map f

theorem scalar (a : Scalar C) (X : J → C) :
    ((bpFuse J C).link X).Arrow ((bpFuse J C).link X)
      (fun j => a.app (X j)) (a.app _) := by
  have e : a.app (bipro X) = bipro.map fun j => a.app (X j) :=
    bipro.ext_out fun j => by rw [bipro.incl_map]; exact a.natural _
  erw [e]; exact arrow _

end bpFuse

namespace Spectrum

variable {I K D : Type} {M : Machine I} (b : Spectrum M D)
  {p : K → M.Pick} {U : UFrame I}

def totalWeight (i) := ∑' j, b.weight i j

theorem pick_cost (k : M.Pick) (i) (X) :
    ((b.pick k).lamp i).ν X = (b.lamp i).ν X / b.weight i (k i) := by
  exact div_mul_eq_mul_div ..

variable {b}

namespace Summable

variable (h : b.Summable p U)
include h

theorem has_pick {P : ∀ i, M.Mask i → Prop} (k : ∀ᶠ i in U.f, ∃ j, P i j) :
    ∃ x, ∀ᶠ i in U.f, P i (p x i) := by
  by_contra n
  have e : ∀ᶠ i in U.f, ∀ j, ¬ P i j :=
    h.split fun x => Ultrafilter.eventually_not.mpr (fun a => n ⟨x,a⟩)
  obtain ⟨_,a,_,b⟩ := (e.and k).exists
  exact a _ b

private theorem limited {w : ∀ i, M.Mask i → ℝ}
    (k : ∀ x, ∃ c, ∀ᶠ i in U.f, w i (p x i) ≤ c) :
    Limited U w := by
  by_cases g : ∀ᶠ i in U.f, Nonempty (M.Mask i)
  · have e : ∀ᶠ i in U.f, ∃ j, ∀ l, w i l ≤ w i j :=
      g.mono fun i _ => Finite.exists_max _
    obtain ⟨x,q⟩ := h.has_pick e
    obtain ⟨c,d⟩ := k x
    exact ⟨c, (q.and d).mono fun _ t j => (t.1 j).trans t.2⟩
  · exact ⟨0, (Ultrafilter.eventually_not.mpr g).mono fun _ t j => (t ⟨j⟩).elim⟩

variable (X : ∀ i, M.Mask i → (b.lamp i).C) (x : ∀ i, (b.lamp i).C)

private theorem uniform {c : ℝ}
    (k : ∀ u, Tendsto
      (fun i => ((b.pick (p u)).lamp i).ν (X i (p u i))) U.f (𝓝 c)) :
    UniformBill U (fun i j => (b.lamp i).ν (X i j) / b.weight i j) c := by
  simp only [pick_cost] at k
  exact ⟨fun _ hd => h.split (fun u => (k u).eventually (ge_mem_nhds hd)),
    fun _ hd => h.split (fun u => (k u).neg.eventually (ge_mem_nhds hd))⟩

variable (e : ∀ i, Nonempty (IsoA (bipro (X i)) (x i)))
include e

private theorem tender [∀ i, Fintype (M.Mask i)] :
    Tender U b.totalWeight (fun i j => (b.lamp i).ν (X i j) / b.weight i j)
      (fun i => (b.lamp i).ν (x i)) where
  bounded := h.bounded
  sum := .of_forall fun i => by
    refine ⟨b.weight i, fun _ => (b.pos ..).le, (tsum_fintype _).symm, ?_⟩
    have d : (b.lamp i).ν (bipro (X i)) = (b.lamp i).ν (x i) :=
      (b.lamp i).film.iso (e i).some
    rw [← d, Lamp.ν_bp]
    exact Finset.sum_congr rfl fun _ _ => (div_mul_cancel₀ _ (b.pos ..).ne').symm

theorem tendsto {c m : ℝ}
    (k : ∀ u, Tendsto
      (fun i => ((b.pick (p u)).lamp i).ν (X i (p u i))) U.f (𝓝 c))
    (t : Tendsto b.totalWeight U.f (𝓝 m)) :
    Tendsto (fun i => (b.lamp i).ν (x i)) U.f (𝓝 (m*c)) := by
  let := fun i => Fintype.ofFinite (M.Mask i)
  exact (h.tender X x e).tendsto (h.uniform X k) t

theorem vanish
    (k : ∀ u, Tendsto
      (fun i => ((b.pick (p u)).lamp i).ν (X i (p u i))) U.f (𝓝 0)) :
    Tendsto (fun i => (b.lamp i).ν (x i)) U.f (𝓝 0) := by
  let := fun i => Fintype.ofFinite (M.Mask i)
  exact (h.tender X x e).minute
    (fun i => (b.lamp i).film.nonneg _) (h.uniform X k).1

theorem bound
    (k : ∀ u, ∃ c, ∀ᶠ i in U.f, ((b.pick (p u)).lamp i).ν (X i (p u i)) ≤ c) :
    ∃ c, ∀ᶠ i in U.f, (b.lamp i).ν (x i) ≤ c := by
  let := fun i => Fintype.ofFinite (M.Mask i)
  simp only [pick_cost] at k
  exact (h.tender X x e).limited (h.limited k)

end Summable

theorem Summable.thin {s : Station I} (h : b.Summable p s.U)
    (X : ∀ i, M.Mask i → (b.lamp i).C) (x : ∀ i, (b.lamp i).C)
    (e : ∀ i, Nonempty (IsoA (bipro (X i)) (x i)))
    (k : ∀ u, Thin s (b.pick (p u)).lamp (fun i => X i (p u i))) :
    Thin s b.lamp x :=
  h.vanish X x e k

end Spectrum

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
