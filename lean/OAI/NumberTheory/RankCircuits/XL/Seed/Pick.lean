module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Refit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)

private lemma allot [Chebot] (n) {C : Type} (P : C → Nat.Primes → Prop)
    (F : Finset C) :
    ∃ T : Finset Nat.Primes, T.card = F.card ∧
      (∀ q ∈ T, d.Good n q) ∧
      ∀ c ∈ F, (∃ q, d.Good n q ∧ P c q) → ∃ q ∈ T, P c q := by
  induction F using Finset.induction with
  | empty => exact ⟨∅,by simp⟩
  | @insert c F m ih =>
    obtain ⟨T,h,g,w⟩ := ih
    have : ∃ q ∉ T, d.Good n q ∧
        ((∃ r, d.Good n r ∧ P c r) → ∃ r ∈ insert q T, P c r) := by
      by_cases e : ∃ q ∉ T, d.Good n q ∧ P c q
      · obtain ⟨q,z,g,p⟩ := e
        exact ⟨q,z,g,fun _ ↦ ⟨q,Finset.mem_insert_self ..,p⟩⟩
      · obtain ⟨q,z,g⟩ := d.another n T
        exact ⟨q,z,g,fun ⟨r,h,p⟩ ↦
          ⟨r,Finset.mem_insert_of_mem (by by_contra m; exact e ⟨r,m,h,p⟩),p⟩⟩
    obtain ⟨q,z,hq,v⟩ := this
    refine ⟨insert q T,by simp [m,z,h],?_,?_⟩
    · intro r mr; rcases Finset.mem_insert.mp mr with rfl|m; exact hq; exact g _ m
    intro c m e; rcases Finset.mem_insert.mp m with rfl|m
    · exact v e
    obtain ⟨r,h,p⟩ := w c m e
    exact ⟨r,Finset.mem_insert_of_mem h,p⟩

variable (s : Salvo K S p)

def Settled (n : ℕ) (T : Finset Nat.Primes) :=
  ∀ q, d.Good n q → ∀ J : Track K S, (∀ v, v.p ≠ q → J.val v = 0) →
    s.erase T J = 0

lemma settle [Chebot] (n) :
    ∃ T : Finset Nat.Primes, T.card = Nat.card (s.new.Registry 1) ∧
      (∀ q ∈ T, d.Good n q) ∧ d.Settled s n T := by
  let _ := Fintype.ofFinite (s.new.Registry 1)
  obtain ⟨T,h,g,w⟩ := d.allot n (fun c q ↦
    ∃ J : Track K S, s.new.file 1 J = c ∧ (∀ v, v.p ≠ q → J.val v = 0)) Finset.univ
  refine ⟨T,by simp [h,Nat.card_eq_fintype_card],g,fun q g J z ↦ ?_⟩
  obtain ⟨r,m,I,e,hI⟩ := w _ (Finset.mem_univ _) ⟨q,g,J,rfl,z⟩
  change s.rub T (s.new.file 1 J) = 0
  rw [← e]
  exact s.rub_zone T (x := (I,0)) (fun v t ↦ by
    change (I.val v : ZMod p) = 0
    rw [hI v (by rintro rfl; contradiction),Int.cast_zero])

lemma void_stop {T} (x : s.Void T) :
    ∃ y : Stop d.b S, s.erase T (lay S y.pen) = x := by
  have := d.night
  have q := s.new.ink_quot (A := s.Void T) (s.erase T) (s.erase_onto T) (s.erase_ink T)
  obtain ⟨J,h,rfl⟩ := q.onto x
  exact Stop.make (A := s.Void T) d.b d.sky q.smooth h

include d in
lemma void_smooth {F : Type} [Field F] [NumberField F] (i : F →+* K) (T) :
    Smooth (A := s.Void T) (over F S) ((s.erase T).comp ((fly i).comp (lay S))) := by
  obtain ⟨r,hr,a⟩ := s.new.open_ball
  refine (softSmooth (A := s.Void T) _).mpr ⟨r,hr,fun x hx ↦ ?_⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,div_token,d.sky.fly_div]
  exact s.erase_ink T ⟨x.lift i,a _ (by simpa [Token.lift_raw] using hx.map i)⟩

lemma dim [Chebot] [Ells] {n T} (h : d.Settled s n T) :
    d.L.Dimmed (s.fade T) := by
  intro g c t x
  obtain ⟨F,f,N,tc,i,hc,den⟩ := d.subcover (.zpowers g) (by
    rintro _ ⟨k,rfl⟩; rw [map_zpow,map_zpow,c.det,one_zpow])
  obtain ⟨z,rfl⟩ := d.void_stop s x
  obtain ⟨y,e,ey⟩ := d.switcheroo z t
  rw [← s.erase_sync,← ey,← (s.erase_sync T).map_sweep,← (s.erase_sync T).map_sweep,
    ← y.lift d.sky hc,← z.lift d.sky hc]
  refine d.transfer c i den (A := s.Void T) (d.void_smooth s i T) n ?_ y z e
  intro w good
  refine h _ good (fly i (lay S w.pen)) (fun v ne ↦ ?_)
  rw [fly_val,hoist_apply,w.away.lay,Stop.pen,V.atom_apply,ite_eq_right]
  intro e; exact ne (by rw [← w.prime,e,below_p])

lemma pick [Chebot] [Ells] (n) :
    ∃ T : Finset Nat.Primes, T.card = Nat.card (s.new.Registry 1) ∧ a.Aux S n T ∧
      Nat.card (d.L.sil (s.twirl T)) * Nat.card (sl p) ≤ (p:ℕ) ^ (T.card+2) := by
  obtain ⟨T,card,g,h⟩ := d.settle s n
  exact ⟨T,card,d.aux g,(d.meter g).budget s (d.aux g).1 d.poem (d.dim s h)⟩
