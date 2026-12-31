module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tracks
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Eventual fitness to rehearse canvases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open Filter FieldSetup
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {I : Type*} {U : UFrame I}
open MGL

lemma coarse_lift {m : I → Micro} (h : BigMicro U m) :
    Tendsto (fun i => (m i).coarse) U.f atTop := by
  have hl : Tendsto (fun i => (m i).lg ^ 3) U.f atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp h.lg
  exact (show Tendsto (fun t => Real.exp t / t) atTop atTop by
    simpa using Real.tendsto_exp_div_pow_atTop 1).comp hl

lemma side_lower {m : I → Micro} (h : BigMicro U m) (x : Chip) :
    Tendsto (fun i => x.side (m i)) U.f (𝓝 0) :=
  -- As for BigMicro.side_small (avoid an import here).
  squeeze_zero (fun _ => by positivity)
    (fun _ => le_div_self (by positivity) (x.eta_pos _) (x.eta_le_one _)) (h.thin x)

lemma cubes_levels (ok : S.OkLie) (n : ℕ) (style : CubeStyle := none) :
    ∃ D, IsCompact D ∧
      ∀ᶠ t in 𝓝 0, ∀ g ∈ (S.chartAt style).cube t,
        ∀ x ∈ S.levels n, (Offset.adel g)⁻¹ • x ∈ D := by
  obtain ⟨N, hN, hn⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  refine ⟨(fun y => (Offset.adel y.1)⁻¹ • y.2) '' (N ×ˢ S.levels n),
    (hN.prod (S.levels.isCompact n)).image
      ((Offset.continuous_adel.comp continuous_fst).inv.smul continuous_snd), ?_⟩

  filter_upwards [(ok.chartAt_ok style).toLocal.near_cube (P := (· ∈ N)) hn] with t ht g hg x hx
  exact ⟨(g,x), ⟨ht g hg, hx⟩, rfl⟩

private structure Awake (l : S.Scope p) (a : S.QuakeShape) (n : ℕ)
    (b : Badge) (L : Lot S) : Prop where
  ord : L.s.color b.col ∈ closure {t | Ordered p a (L.s.side b.col) t}
  bd {X : l.Plate a (L.s.side b.col)} (hx : X.Realized) (th : X.Thick n)
    {g} (hg : g ∈ (S.chartAt (L.x b).style).cube ((L.x b).side (L.lens.micro b))) {x}
    (hm : x ∈ S.levels n) (hh : toAuto X.h = (Offset.adel g)⁻¹ • x)
    (v j t) :
    (X.path (S.dial (L.s.color b.col) v) j t).Bounded (L.lens.micro b).coarse

lemma Stable.ready (ok : S.OkLie) (hk : l.Kinematics) (hl : l.HeightLaws)
    {L : I → Lot S} (h : Stable p U a L) (n : ℕ) :
    ∀ᶠ i in U.f, (L i).Ready l a n := by
  obtain ⟨A, x, eq, hh⟩ := h
  have aw : ∀ᶠ i in U.f, ∀ b : A, Awake l a n b (L i) := by
    apply eventually_all.mpr
    rintro ⟨b, hb⟩
    obtain ⟨D, hD, comps⟩ := cubes_levels ok n (x b).style
    obtain ⟨big, B, hB⟩ := hh b hb
    obtain ⟨C, -, hC⟩ := hl.compact_bound B n hD
    filter_upwards [hB, (coarse_lift big).eventually (eventually_ge_atTop C),
      (side_lower big (x b)).eventually comps] with i hi hiC hx
    refine ⟨hi.2.2, ?_⟩
    rintro X hreal ht g hg y hy e v j t
    rw [(eq i).2] at hg
    have hd : toAuto X.h ∈ D := e.symm ▸ hx g hg y hy
    exact (hC hreal ht hd hi.2.1 v j t).mono hiC
  filter_upwards [aw] with i hi
  have ha (j : (L i).roll.Index) : Awake l a n j.1 (L i) :=
    hi ⟨j.1, ((eq i).1 ▸ j.1.2 : (j.1 : Badge) ∈ A)⟩
  refine ⟨fun j _ => hk.sorted (ha j).ord _, ?_⟩
  intro τ P hp j r X hx
  have ht : X.Thick n := (hx.presents.thick_iff n).mpr (hp.tier.bound _)
  exact (ha j).bd hx.realized ht (hp.inside _ j.1.2) hp.tier.label hx.label _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
