module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Phonograph
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard.Glimpse
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault

/-! Wardrobe lock: full reserve horizontal prices at both scales. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Deck
open Filter _root_.Topology Wall FieldSetup Pie AG Campaign
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} {s : Study l I}
    (t : Deck s) {d : Dress} (hd : s.Wears d) (Y : t.D.Rig) (P : Reserve)

abbrev ward :=
  t.k.ward Y (dyed s Y t.k) (G s hd) s.r s.U d.hull P ((G s hd).viewsOf s.r.v rfl)

lemma fee (n) :
    (t.ward hd Y P).fee n = voice ((G s hd).glimpse (r := s.r) rfl Y n) := rfl

lemma σ : (t.ward hd Y P).σ = 1 := s.sigma d


lemma L :
    (t.ward hd Y P).L =
    t.k.price Y (dyed s Y t.k)
      ((g s).split ((G s hd).fresco s.r.s0 s.r.x P d.hull)) := rfl

lemma L_full :
    (t.ward hd Y ⊤).L = (((d.n : ℝ)+1)*d.W) • targetH s Y := by
  rw [L, full_eq, map_smul, target_cost]

lemma L_reserve :
    (t.ward hd Y d.reserve).L = ((d.n : ℝ)*d.W) • targetH s Y := by
  rw [L, reserve_eq, map_smul, target_cost]

lemma gross :
    (t.ward hd Y P).C.gross (t.ward hd Y P).L = s.r.s0.wage s.r.x P d.hull := by
  have ss : s.r.s0.sigma d.hull = 1 := s.sigma d
  rw [L]
  change (t.k.crop Y).gross _ = _
  rw [Crown.gross_split, Schedule.wage, ss, one_mul, Fintype.prod_unique]
  conv => rhs; rw [hd.hull, Finset.prod_singleton]
  rfl

lemma harvest : (t.ward hd Y ⊤).C.gross (t.ward hd Y ⊤).L = s.t.sched.harvest d.hull :=
  (gross ..).trans hd.wage


lemma weak (sel : P = ⊤ ∨ P = d.reserve) :
    (t.ward hd Y P).L ∈ Y.farm.special.gd.weak := by
  have hp : (0:ℝ) < d.W := by exact_mod_cast d.positive
  rcases sel with rfl | rfl
  · rw [L_full]
    exact Y.farm.special.gd.weak.smul_mem (by positivity) (value_weak s Y t.k (prism s))
  · rw [L_reserve]
    exact Y.farm.special.gd.weak.smul_mem (by positivity) (value_weak s Y t.k (prism s))


attribute [local instance] ordinaryActOnStrings
attribute [local instance high] ordinarySMul

lemma posts {c : Census} (hc : c.Shines) (hk : c.accept t.k) (ht : t.Ready) :
    (G s hd).Posts rfl Y (t.ward hd Y P) := by
  refine ⟨rfl, fun x n => ?_⟩
  rw [fee]
  apply Airworthy.tendsto _ x
  obtain ⟨_,hr⟩ := (hc.proper hk ht.fit Y).regular n
  let := (l.setting Unit).action
  obtain ⟨_,hb⟩ := hr.bounded
  exact ⟨_,fun _ => hb ..⟩


universe u

abbrev watcher := (G s hd).watcher s.r.v
abbrev view := ((watcher hd).view)
abbrev hv : (view hd).Views d.hull.slots := (G s hd).viewsOf s.r.v rfl

lemma full {c : Census} (hc : c.Radiant) (hk : c.accept t.k) (ht : t.Ready)
    (sel : P = ⊤ ∨ P = d.reserve)
    {A : Type u} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    [WarrantLaw.{0,u}] (v : Viewport s.U)
    {p : Surface (s.U.Sky (s.sites d)) A}
    (shelf : p.Shelf (s.r.Home s.U d.hull) (s.r.s0.wage s.r.x P d.hull))
    (vital : ∀ f : Lens ((g s).scene (g s).base (z s)),
      (view hd).Matched s.r.v0 s.r.s0 s.r.x P d.hull _ f.w f.V →
      VitalAt s.r d.hull v p (watcher hd) (hv hd) f) :
    (t.ward hd Y P).Full p (s.r.Home s.U d.hull) := by
  refine ⟨?_, ?_, weak _ _ _ _ sel⟩
  · obtain ⟨f, pass, match_⟩ := hc.lens hk Y (dyed s Y t.k) (G s hd) s.r.v0
      s.r.s0 s.r.x P d.hull ht.fit (fun _ => legal s)
    exact Statute.Warrant.upper ⟨hc.proper hk ht.fit Y, f, pass, vital f match_⟩
      ((watcher hd).home s.r s.U d.hull (hv hd))
  · rwa [σ, one_mul, gross]

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Deck

