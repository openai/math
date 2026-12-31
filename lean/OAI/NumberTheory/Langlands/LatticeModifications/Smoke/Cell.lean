module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Declination

/-! Making arrows passive by opening a battery — explicit step/annual correspondence -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A

/-- Explicit battery. -/
structure Cell (f : Starlight) (U : UFrame I) [Serre.Available.{0}] where
  wire : f.cord U
  one (i) : len _ ((f.via U wire).rep i) = 1

variable (d : Cell f U)

abbrev Cell.val := f.via U d.wire
abbrev Cell.Annual := ∀ i, IsoA (f.W.F (tUnit _)) (f.W.F (d.val.rep i))
abbrev Cell.Charge := IsoA (F (tUnit _)) (F d.val)
abbrev Cell.paid (u : d.Annual) : d.Charge e := (Q).iso _ _ u

lemma Cell.len_val : len _ d.val = 1 :=
  tendsto_nhds_unique (U.ranked_transfers _ d.val)
    (tendsto_const_nhds.congr fun i => (d.one i).symm)

abbrev PYear (x y : f.A U) := ∀ i, Mor (x.rep i) (y.rep i)
abbrev AYear (x y : f.A U) := ∀ i, f.W.arr (x.rep i) (y.rep i)

variable {d} (u : d.Annual)

lemma addition (x : f.A U) :
    ((A).addIso (d.paid e u) x).hom =
      e.toEcho.cue _ _ (fun i => (f.W.A.addIso (u i) (x.rep i)).hom) := by
  have r : (tRUnit x).inv = (P).map _ _ (fun i => (tRUnit (x.rep i)).inv) := rfl
  change (F).map (tRUnit x).inv ≫ₐ
    (A).wl x (e.toEcho.cue (tUnit _) d.val (fun i => (u i).hom)) = _
  rw [r,e.toEcho.map,e.toEcho.wl,e.toEcho.seq]
  rfl

variable {x y : f.A U}

def Opens (a : AYear x y) (g : PYear (x ⊗ₒ d.val) (y ⊗ₒ d.val)) :=
  ∀ᶠ i in U.f, f.W.F.map (g i) = f.W.A.openR (u i) (a i)

lemma Opens.step {u : d.Annual} {a : AYear x y}
    {g : PYear (x ⊗ₒ d.val) (y ⊗ₒ d.val)} (w : Opens u a g) :
    (F).map ((P).map _ _ g) = (A).openR (d.paid e u) (e.toEcho.cue x y a) := by
  apply ((A).addIso (d.paid e u) x).hom_isIso.cancel_left.mp
  rw [Active.openR,IsoA.hom_inv_seq,addition,addition,e.toEcho.map,e.toEcho.seq,e.toEcho.seq]
  apply (Q).map_congr_ae
  exact w.mono fun i wi => by
    rw [wi,Active.openR,IsoA.hom_inv_seq]

omit [Serre.Available] in
private lemma roster [U.CI] [Countable K] :
    ∃ a : I → Finset K, ∀ k, ∀ᶠ i in U.f, k ∈ a i := by
  obtain ⟨g,w⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨v,h⟩ : ∃ v : ℕ → Finset K, Tendsto v atTop atTop := exists_seq_tendsto _
  exact ⟨_, fun k => (h.comp w).eventually (eventually_finset_mem_atTop k)⟩

/-- Countably many openings at once. -/
lemma opens [U.CI] [Countable K] {x y : K → f.A U} (a : ∀ k, AYear (x k) (y k)) :
    ∃ (d : Cell f U) (u : d.Annual), ∀ k, ∃ g, Opens u (a k) g := by
  classical
  obtain ⟨v,hv⟩ := roster (K := K) (U := U)
  choose c u hc _ w using fun i =>
    f.tight.spread (fun k : ↥(v i) => a k.val i) f.T.bank_top (fun _ => f.W.stored.supports_top _)
  let t : f.cord U :=
    ⟨fun i => f.t.expand (c i),1,Eventually.of_forall fun i => (hc i).le⟩
  let d : Cell f U := ⟨t,fun i => (f.tight.fits.weight f.scale (t.1 i)).trans (hc i)⟩
  refine ⟨d,u,fun k => ?_⟩
  let g : PYear (x k ⊗ₒ d.val) (y k ⊗ₒ d.val) :=
    fun i => if h : k ∈ v i then (w i ⟨k,h⟩).choose else 0
  refine ⟨g,(hv k).mono fun i hi => ?_⟩
  simp only [g,hi,↓reduceDIte]
  exact (w i ⟨k,hi⟩).choose_spec

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
