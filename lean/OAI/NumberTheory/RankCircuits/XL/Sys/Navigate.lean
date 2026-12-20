module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Tracks
public import OAI.NumberTheory.RankCircuits.XL.Sys.Reel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes} {b : Bay p} {goal N}
variable (H : Type) [AddCommGroup H] [Module ℤ_[p] H]
  [DistribMulAction GA H] [SMulCommClass GA ℤ_[p] H]

/-- Base levels, blank at p. -/
abbrev Harbor (L : Level) (U : Finset Primes) :=
  fixedSpace ℤ_[p] H (blank p (rim U L))

variable {H}

omit [DistribMulAction GA H] [SMulCommClass GA ℤ_[p] H] in
lemma visible_mono {tr : GQ → End ℤ_[p] H} {M P : Submodule ℤ_[p] H}
    {a : Anchor p} {W : Packet a}
    (le : M ≤ P) (h : Visible tr M W) : Visible tr P W := by
  intro ε hε
  obtain ⟨s,sub,test⟩ := h ε hε
  exact ⟨s,fun _ m => le (sub _ m),test⟩

/-- Interface used by navigation. -/
structure Sounding (b : Bay p) (tr : GQ → End ℤ_[p] H)
    (heard : Level → b.packets → Prop) : Prop where
  centered (x : H) : Centered x
  spring {S R L} : Shore p S R L →
    Spring b.anchor S R (reel p H) tr (Harbor H L)
  visible {L} : Calm p L → ∀ {W}, heard L W →
    Visible tr (fixedSpace ℤ_[p] H L) W

  spectral {L} : Calm p L → ∀ x : H, Fixed L x →
    ∃ s : Finset b.packets, (∀ W ∈ s, heard L W) ∧ Supported tr s x
  good {L} : Calm p L → ∀ {W}, heard L W → ∀ q ≠ p, L q = ⊤ → W.Ur q
  typhoon {T L f k} {V : b.packets} :
    Typhoon T L f k V → heard L V → ∃ W, heard L W ∧ After T f k W

variable {tr : GQ → End ℤ_[p] H} {heard : Level → b.packets → Prop}

lemma Sounding.extract [AdSmooth H] (s : Sounding b tr heard)
    {L : Level} (sl : Stock L) {Z : b.packets}
    (vis : Visible tr (fixedSpace ℤ_[p] H (blank p L)) Z)
    (f : Script p) (hf : page Z f ≠ 0) :
    ∃ n ≥ 2, ∃ W, heard (plug p n L) W ∧ page W f ≠ 0 := by
  by_contra no
  obtain ⟨t,sub,test⟩ := vis _ (norm_pos_iff.mpr hf)
  apply lt_irrefl _ (test f ?_)
  intro x hx
  obtain ⟨n,hn,fx⟩ := some_plug (show Fixed (blank p L) x from sub x hx) (s.centered x) 2
  obtain ⟨u,here,act⟩ := s.spectral (sl.calm _ hn) x fx
  exact act f (fun W hw => by_contra fun nz => no ⟨n,hn,W,here W hw,nz⟩)

namespace Voyage

variable [Inertia] [AdSmooth H] (v : Voyage b goal N)

lemma embark (s : Sounding b tr heard)
    (vis : Visible tr (Harbor H v.L v.sourceU) v.Z) :
    ∃ W : b.packets, Endpt v.R W v.sourceU ∧
      Visible tr (Harbor H v.L v.sourceU) W ∧ v.Tracks W v.Y := by
  rcases v.zone.prime with hp|hp
  · obtain ⟨f,sel⟩ := v.selector
    have st : Stock (rim v.sourceU v.L) := dress_stock v.stock
    obtain ⟨n,hn,V,hV,nz⟩ := s.extract st vis f ((sel v.Z).mpr (fun _ _ => rfl))
    obtain ⟨k,data,done⟩ := v.three hp hn ((sel V).mp nz)
    obtain ⟨W,hW,new⟩ := s.typhoon data hV
    have vw := s.visible (st.calm p hn) hW
    refine ⟨W, ?_, visible_mono ?_ vw, done W new⟩
    · refine ⟨v.source_end.sub, ?_, fun q hr hu => ?_, ?_⟩
      · simp [v.source_empty hp]
      · apply s.good (st.calm p hn) hW q (v.shore.ne hr)
        rw [plug_ne _ _ (v.shore.ne hr), rim_out hu, v.clear hr]
      · simp [v.source_empty hp]
    · intro x hx
      exact Fixed.mono hx (blank_le_plug _ _ _)
  · exact ⟨v.Z,v.source_end,vis,v.five hp⟩

theorem navigate [Standard] (s : Sounding b tr heard)
    (vis : Visible tr (Harbor H v.L v.sourceU) v.Z) :
    Sun (reel p H) tr (Harbor H v.L v.targetU) v.Y := by
  obtain ⟨W,e,d,t⟩ := v.embark s vis
  exact Standard.lift v.zone (s.spring v.shore) e d v.target_end v.target.solid v.good
    (fun q hs hr qp => t q (v.mem_locked.mpr ⟨hs,hr,qp⟩))

/-- Reformat output at an away principal level. -/
theorem sunshine [Standard] (s : Sounding b tr heard)
    (vis : Visible tr (Harbor H v.L v.sourceU) v.Z) :
    ∃ M : ℕ, M ≠ 0 ∧ ∃ C : ℕ, ∀ m : ℕ, ∃ x : H,
      Fixed (blank p (Level.full M)) x ∧ addOrderOf x = p.val ^ m ∧
      Iw.Cool (Iw.kPieces (reel p H)) (C*m) x ∧ Eigen tr goal.tr x := by
  obtain ⟨C,sun⟩ := v.navigate s vis
  have g : Stock (rim v.targetU v.L) := dress_stock v.stock
  obtain ⟨M,nz,le⟩ := g.good.exists_full
  refine ⟨M,nz,C,fun m => ?_⟩
  obtain ⟨x,hx,e,c,h⟩ := sun m
  refine ⟨x,Fixed.mono hx (blank_mono _ le),e,c,fun t => ?_⟩
  rw [h t, ownTr, v.target.tr, unink_ink]
