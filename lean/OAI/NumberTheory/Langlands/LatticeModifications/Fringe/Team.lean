module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Cost

/-!
# Universal reliability
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG CategoryTheory GhostSystem.Lat
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {G : GD X} {H : GD Y} {s : GhostSystem p G n}
  {L M N : s.Lat} {f : Y ⟶ X}

def Good (L M : s.Lat) (a : EPic G) : Prop :=
  ∀ ⦃X' : Space k⦄ ⦃G' : GD X'⦄ [PerfectLocal p X'] [PerfectLocal p G'.arr]
    ⦃f : X' ⟶ X⦄ (u : G'.Map G f) {b : EPic G'},
    Wage (L.pull u) (M.pull u) b → EPic.pull u a = b

def Resolves (L M : s.Lat) : Prop :=
  ∀ ⦃a b : EPic G⦄,
    (∀ {X' : Space k} {G' : GD X'} [PerfectLocal p X'] [PerfectLocal p G'.arr]
      {f : X' ⟶ X} (u : G'.Map G f) {c : EPic G'},
      Wage (L.pull u) (M.pull u) c → EPic.pull u a = EPic.pull u b) →
    a = b

def ResolvesQ (L M : s.Lat) : Prop :=
  ∀ ⦃a b : Coin G⦄,
    (∀ {X' : Space k} {G' : GD X'} [PerfectLocal p X'] [PerfectLocal p G'.arr]
      {f : X' ⟶ X} (u : G'.Map G f) {c : EPic G'},
      Wage (L.pull u) (M.pull u) c → EPic.pullQ u a = EPic.pullQ u b) →
    a = b

structure Team (L M : s.Lat) : Prop where
  coin : ∃ a, Good L M a
  solves : Resolves L M
  solvesQ : ResolvesQ L M

variable {a b : EPic G}

lemma Good.pull (ha : Good L M a) (u : H.Map G f) :
    Good (L.pull u) (M.pull u) (EPic.pull u a) := by
  intro X' G' _ _ _ v b w
  rw [← EPic.pull_comp]
  exact ha _ w

lemma Resolves.unique (r : Resolves L M) (ha : Good L M a) (hb : Good L M b) : a = b :=
  r (fun u _ w => (ha u w).trans (hb u w).symm)
section
variable [PerfectLocal p X] [PerfectLocal p G.arr]

lemma fee_good {r : ℕ} (h : L.Down r M) : Good L M (fee h) := by
  intro X' G' _ _ _ u b w
  rw [fee_pull]
  exact (w.cost (h.pull u)).symm

lemma Good.at_wage (ha : Good L M a) (w : Wage L M b) : a = b := by
  rw [← EPic.pull_id a]
  exact ha _ w

variable (p k) in
def TeamLaw : Prop :=
  ∀ ⦃n⦄ ⦃X : Space k⦄ ⦃G : GD X⦄ ⦃s : GhostSystem p G n⦄
    [PerfectLocal p X] [PerfectLocal p G.arr] ⦃L M : s.Lat⦄,
    L.Near M → M ≤ L → Team L M

end

structure Bond (L M : s.Lat) : Prop where
  near : L.Near M
  le : M ≤ L

omit [PerfectRing k p] in
lemma Bond.refl (L : s.Lat) : Bond L L := ⟨.refl _,le_rfl⟩

omit [PerfectRing k p] in
lemma Bond.pull (l : Bond L M) (u : H.Map G f) : Bond (L.pull u) (M.pull u) :=
  ⟨l.near.pull u,fun _ _ x => l.le (f.app x)⟩

omit [PerfectRing k p] in
lemma Bond.trans (l : Bond L M) (m : Bond M N) : Bond L N :=
  ⟨l.near.trans m.near,m.le.trans l.le⟩

omit [PerfectRing k p] in
lemma common (h : L.Near M) : ∃ N, Bond L N ∧ Bond M N := by
  obtain ⟨d,hd⟩ := h
  exact ⟨L.shrink d, ⟨near_shrink _ _, fun _ _ _ => (Within.refl d _).forward⟩,
    ⟨(Near.symm ⟨d,hd⟩).trans (near_shrink _ _), fun _ _ x => (hd x).forward⟩⟩

def price (L M : s.Lat) : EPic G := Classical.epsilon (Good L M)

namespace TeamLaw

variable [PerfectLocal p X] [PerfectLocal p G.arr] (t : TeamLaw p k)
include t

lemma good (l : Bond L M) : Good L M (price L M) :=
  Classical.epsilon_spec (t l.near l.le).coin

lemma solves (l : Bond L M) : Resolves L M := (t l.near l.le).solves

lemma pull [PerfectLocal p Y] [PerfectLocal p H.arr] (l : Bond L M) (u : H.Map G f) :
    EPic.pull u (price L M) = price (L.pull u) (M.pull u) :=
  (t.solves (l.pull u)).unique ((t.good l).pull u) (t.good (l.pull u))

lemma two {P : s.Lat} (l : Bond L M) (m : Bond N P)
    (h : ∀ {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
      {f : Y ⟶ X} (u : H.Map G f) {x y : EPic H}, Wage (L.pull u) (M.pull u) x →
      Wage (N.pull u) (P.pull u) y → EPic.pull u a = EPic.pull u b) : a = b := by
  apply t.solves l
  intro Y H _ _ _ u x w
  apply t.solves (m.pull u)
  intro Z J _ _ _ v y z
  rw [← EPic.pull_comp,← EPic.pull_comp]
  exact h _ (w.pull v) z

lemma add (l : Bond L M) (m : Bond M N) : price L M + price M N = price L N :=
  t.two l m (fun u _ _ w z => by
    rw [map_add,t.good l u w,t.good m u z,t.good (l.trans m) u (w.plus z)])

end TeamLaw

/-- Fallback value outside the domain of interest. -/
def delta (L M : s.Lat) : EPic G :=
  Classical.epsilon fun a => ∃ N, Bond L N ∧ Bond M N ∧ a = price L N - price M N

namespace TeamLaw

variable [PerfectLocal p X] [PerfectLocal p G.arr] (t : TeamLaw p k)
include t

lemma diff (l : Bond L N) (m : Bond M N) : delta L M = price L N - price M N := by
  obtain ⟨P,p,q,e⟩ : ∃ P, Bond L P ∧ Bond M P ∧ delta L M = price L P - price M P :=
    Classical.epsilon_spec (show ∃ a, ∃ P, Bond L P ∧ Bond M P ∧ a = price L P - price M P from ⟨_,N,l,m,rfl⟩)
  obtain ⟨B,n,r⟩ := common (l.near.symm.trans p.near)
  rw [e, ← add_sub_add_right_eq_sub _ _ (price P B), t.add p r,t.add q r,
    ← t.add l n,← t.add m n]
  simp

lemma down {r} (h : L.Down r M) : delta L M = fee h := by
  have l : Bond L M := ⟨h.near,h.le⟩
  rw [t.diff l (.refl _), (t.good (.refl M)).at_wage (.empty _),sub_zero]
  exact (t.solves l).unique (t.good l) (fee_good h)

lemma plus (l : L.Near M) (m : M.Near N) : delta L M + delta M N = delta L N := by
  obtain ⟨P,a,b⟩ := common l
  obtain ⟨B,s,c⟩ := common (b.near.symm.trans m)
  rw [t.diff (a.trans s) (b.trans s), t.diff (b.trans s) c,t.diff (a.trans s) c]
  exact sub_add_sub_cancel ..

lemma base_change [PerfectLocal p Y] [PerfectLocal p H.arr] (l : L.Near M) (u : H.Map G f) :
    EPic.pull u (delta L M) = delta (L.pull u) (M.pull u) := by
  obtain ⟨P,a,b⟩ := common l
  rw [t.diff a b,map_sub,t.pull a,t.pull b,t.diff (a.pull u) (b.pull u)]

theorem api : RelPicAPI p k where
  exists_laws := by
    refine ⟨⟨fun L M => (1 : ℚ) ⊗ₜ[ℤ] delta L M⟩, ⟨fun h => ?_, fun h j => ?_, fun h _ u => ?_⟩⟩
    · dsimp only
      rw [t.down h]
    · dsimp only
      rw [← TensorProduct.tmul_add, t.plus h j]
    · dsimp only
      rw [EPic.pullQ_tmul, t.base_change h u]
  resolve l _ _ h := by
    obtain ⟨P,a,b⟩ := common l
    apply (t a.near a.le).solvesQ
    intro Y H _ _ _ u x w
    apply (t (b.pull u).near (b.pull u).le).solvesQ
    intro Z J _ _ _ v y z
    rw [← EPic.pullQ_comp,← EPic.pullQ_comp]
    exact h _ (.trans (w.pull v).walk z.walk.symm)

end TeamLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
