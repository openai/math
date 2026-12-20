module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Roadstead
public import OAI.NumberTheory.RankCircuits.XL.Sys.TyphoonLaw
import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

lemma gem_order (q : Primes) : orderOf (gem q) = q.val - 1 := by
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective]
  exact (primitive_cycl₁_tau q).eq_orderOf.symm

variable {p : Primes} {Q S : Finset Primes} {n : ℕ}

/-- The properties needed on top of grid readiness:
away from p (already), and excluding special packets. -/
structure Dry (b : Bay p) (n : ℕ) (Q : Finset Primes) : Prop extends GridOK p n Q where
  harsh (q : Primes) (hq : q ∈ Q) (V : b.packets) : ¬ V.St q

lemma Dry.of_aux {b : Bay p} (hn : 1 ≤ n) (hm : p ∈ S) (aux : b.anchor.Aux S n Q) :
    Dry b n Q where
  hp := b.large
  np := Finset.disjoint_right.mp aux.1 hm
  ord := gem_order
  dv q hq := (Nat.modEq_iff_dvd' q.property.pos).mp (aux.2 q hq).1.symm
  harsh q hq V := by
    rintro ⟨s, -, e⟩
    have m : (q.val : ZMod p) = 1 := by
      have := (aux.2 q hq).1.of_dvd (dvd_pow_self p.val (by omega : n ≠ 0))
      rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at this
    have r := (V.here q).reduces_tr (frob q)
    have eq := r.unique (e.symm ▸
      ((Reduces.intCast (p := p) (s : ℤ)).mul ((Reduces.natCast q.val).add .one)))
    change b.anchor.bar.trFr q = _ at eq
    apply (aux.2 q hq).2
    rw [eq,m]
    rcases Int.units_eq_one_or s with rfl|rfl <;> simp <;> ring

lemma GridOK.reps (ok : GridOK p n Q) (L : Level) :
    Reps (hiGrid p Q L).ka (loGrid p n Q L).ka (@grid p n Q) :=
  ⟨grid_mem ok.np L, ok.cover L, ok.unique L⟩

lemma grid_normalizes (L : Level) :
    (hiGrid p Q L).Normalizes (loGrid p n Q L) := by
  intro q
  unfold hiGrid loGrid
  by_cases h : q = p
  · subst q
    rw [plug_self, plug_self]
    unfold pool
    exact Subgroup.le_normalizer_of_normal
  rw [plug_ne _ _ h, plug_ne _ _ h]
  by_cases k : q ∈ Q
  · rw [rim_in k, dress_in k, Subgroup.le_normalizer_iff]
    intro g hg s hs
    simpa using cut_conj q _ ((flag q 1).inv_mem hg) hs
  rw [rim_out k, dress_out k]
  exact Subgroup.le_normalizer

/-- Diamond difference law on the discrete module. -/
lemma Bay.jewel_add [TyphoonLaw] [Current] (b : Bay p)
    {q : Primes} (ne : q ≠ p) {d : ℕ} {x : b.H} (hx : Stable q (cut q d) x) :
    jewel q • x + (jewel q)⁻¹ • x = b.tr (loc q (tau q)) x := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have c' : Calm p (L.set q (cut q d)) := c.set ne (open_cut ..) (center_le_cut ..)
  refine (b.post_pier c'.good).detect (b.flow.spills c')
    (fun x => jewel q • x + (jewel q)⁻¹ • x = b.tr (loc q (tau q)) x)
    (by simp) ?_ ?_ (f.set hx)
  · intro x y e h
    rw [smul_add, smul_add (jewel q)⁻¹, add_add_add_comm, e, h, map_add]
  · intro V y m _ e
    have s := (pier_over.mp m).stable q
    rw [Level.set_self] at s
    have h := e.jewel_add ne (s.mono (ball_le_cut ..)) (s _ (cut_upper ..))
    exact DFunLike.congr_fun (h.trans (e _).symm) 1

lemma Bay.jewel_inert [TyphoonLaw] [Current] (b : Bay p)
    {q : Primes} (ne : q ≠ p) (d : ℕ) :
    ∃ g ∈ inertia q, ∀ x : b.H, Stable q (cut q d) x →
      jewel q • jewel q • x + x = jewel q • b.tr (loc q g) x := by
  refine ⟨tau q,tau_mem q,fun x hx => ?_⟩
  rw [← b.jewel_add ne hx, smul_add, smul_inv_smul]
