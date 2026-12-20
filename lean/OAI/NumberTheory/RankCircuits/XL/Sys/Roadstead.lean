module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Reel
public import OAI.NumberTheory.RankCircuits.XL.Sys.Radiance
public import OAI.NumberTheory.RankCircuits.XL.Sys.Words
public import OAI.NumberTheory.RankCircuits.XL.Patch.Standard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open Patch Iw
attribute [local instance] ink_continuousSMul

namespace Bay

variable {p : Primes} {b : Bay p} {S : Submodule ℤ_[p] b.H}
  {V : b.packets} {L : Level}

lemma Eigen.script {x : b.sea} (e : b.Eigen V x) (f : Script p) :
    Wave.act (QL p) (play b.tr f) x = page V f • x :=
  word_wave (f := b.tr) (a := V.tr) e f

lemma Post.visible [Width] (h : b.Post S) (hx : b.Occurs S V) : Visible b.tr S V := by
  obtain ⟨x,m,n,e⟩ := hx
  intro ε hε
  obtain ⟨s,hs,t⟩ := h.sense.listen_eigen m n (Metric.ball_mem_nhds _ hε)
  refine ⟨s,hs,fun f hf => ?_⟩
  have := t _ _ (word_move h.closed f) hf (e.script f)
  rwa [Metric.mem_ball, dist_zero_right] at this

lemma Post.support [Current] (h : b.Post S) (hs : Spills S) {x} (hx : x ∈ S) :
    ∃ s : Finset b.packets, (∀ V ∈ s, b.Occurs S V) ∧ Supported b.tr s x := by
  classical
  revert x
  apply h.detect hs (fun x => ∃ s, _ ∧ Supported b.tr s x)
  · exact ⟨∅,by simp,fun _ _ => map_zero _⟩
  · rintro x y ⟨s,h₁,hx⟩ ⟨t,h₂,hy⟩
    refine ⟨s ∪ t,fun V hv => (Finset.mem_union.mp hv).elim (h₁ V) (h₂ V),fun f hf => ?_⟩

    rw [map_add, hx f (fun _ hv => hf _ (Finset.mem_union_left _ hv)),
      hy f (fun _ hv => hf _ (Finset.mem_union_right _ hv)), add_zero]
  · intro V y m n e
    refine ⟨{V},?_,fun f hf => ?_⟩
    · simpa using show b.Occurs S V from ⟨y,m,n,e⟩
    · have t := e.script f
      rw [hf V (Finset.mem_singleton_self _), zero_smul] at t
      exact DFunLike.congr_fun t 1

variable (b)

abbrev wheel := reel p b.H
abbrev j (Q) := facet p b.H Q

lemma roll_tr (a : GA) (g : GQ) : Commute (roll p b.H a) (b.tr g) :=
  Commute.symm (LinearMap.ext (b.tr_ga g a))

lemma holds_tr (L : Level) : Holds b.tr (b.pier L) :=
  fun g _ hx => Fixed.map hx _ (b.tr_ga g)

lemma holds_wheel (L : Level) : Holds (⇑b.wheel) (b.pier (blank p L)) :=
  fun _ _ hx => blank_local hx _

lemma spin [Width] : Spin b.wheel :=
  reel_spin SymH.centered b.floats

lemma res_smul {x : b.H} (h : p.val • x = 0) (g : GQ) :
    resTr b.anchor g • x = b.seed.tr g • x := by
  apply smul_of_residue (n := 1) (by simpa)
  rw [residue_eq_iff, pow_one, ← Auto.toZMod_eq_zero]
  simp [resTr, b.bar_trace]

variable [Chebot] [Cofree] [Sea] [Width]

lemma res_fixed {x : b.H} (e : Patch.Eigen b.tr (resTr b.anchor) x)
    (f : GQ) (hf : f ∈ b.anchor.bar.rho.ker) :
    f • x = x := by
  apply b.ringing.fixed b.awake
  intro g
  change b.tr _ _ = b.tr _ _
  rw [e, e, resTr, resTr, Resid.tr, Resid.tr, map_mul,
    show b.anchor.bar.rho f = 1 from hf, one_mul]

lemma base (st : Stock L) :
    Base b.anchor b.wheel b.tr (b.pier (blank p L)) where
  holds_wheel := b.holds_wheel L
  holds_tr := b.holds_tr _
  finite := by
    refine (SymH.finite _ _ (st.plug p 2).good 1).subset ?_
    rintro x ⟨m,k,f⟩
    exact ⟨(fixed_plug x.centered).mpr ⟨m,f⟩, by simpa⟩
  gk := by
    have op : IsOpen (b.anchor.bar.rho.ker : Set GQ) :=
      (isOpen_discrete ({1} : Set _)).preimage b.anchor.bar.continuous
    obtain ⟨B,n,d,l,out⟩ := st.gk_bound p
    obtain ⟨C,hC⟩ := (Sea.buoyant b).bound _ op B n d
    refine ⟨C,fun m s hs => hC m s (fun x hx => ?_)⟩
    obtain ⟨fx,k,e,f⟩ := hs x hx
    refine ⟨k, ((fixed_plug x.centered).mpr ⟨fx,f⟩).mono (l m), b.res_fixed e, ?_⟩

    intro q nq
    have qp : q ≠ p := fun t => nq (t ▸ d)
    have sph : Sph q x := Fixed.sph fx ((blank_ne _ qp).trans (out q nq))
    rw [← b.es qp sph, e]
    exact b.res_smul k _
