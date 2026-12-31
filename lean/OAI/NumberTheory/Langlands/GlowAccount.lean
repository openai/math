module

public import OAI.NumberTheory.Langlands.LatticeModifications.Afterimage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

/-!
# Supplying accounts
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib
open Supply

variable {I : Type} {M : Machine I} {p q : Batch M.N} (r : Rib p q)
include r

lemma use_eq : p.use = q.use := by
  funext i
  ext
  rw [Batch.use, Batch.use]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, word]
  rw [← (r i).reindex.exists_congr_right]
  simp_rw [(r i).degree]

lemma rank_eq (i : I) (j : (p i).idx) :
    (M.bench i).rank ((p i).term j).aux =
      (M.bench i).rank ((q i).term ((r i).reindex j)).aux :=
  ((M.bench i).iso_iff ..).mp ⟨(M.bench i).F.iso ((r i).iso j)⟩

lemma weight_eq : weight M p = weight M q := by
  funext i
  exact Fintype.sum_equiv (r i).reindex _ _ (r.rank_eq i)

variable {s : Station I} {m : I → Marker} {x : Qty}

lemma badge (h : Badge s p m) : Badge s q m := by
  filter_upwards [h] with i hi
  refine ⟨fun j => ?_, hi.2⟩
  obtain ⟨k,rfl⟩ := (r i).reindex.surjective j
  rw [word, ← (r i).degree]
  exact hi.1 k


lemma swarm (h : Swarm s x p) : Swarm s x q where
  width := by
    obtain ⟨y,b,v⟩ := h.width
    refine ⟨y,b,?_⟩
    filter_upwards [v] with i hi j
    obtain ⟨k,rfl⟩ := (r i).reindex.surjective j
    dsimp only
    rw [word, ← (r i).degree]
    exact hi k
  allowed := by rw [← r.use_eq]; exact h.allowed
  spare := by rw [← r.use_eq]; exact h.spare
  white := h.white
  markers := by
    obtain ⟨t,v⟩ := h.markers
    refine ⟨t,?_⟩
    filter_upwards [v] with i hi
    obtain ⟨m,b,k⟩ := hi
    refine ⟨fun j => m ((r i).reindex.symm j), fun j => ?_, le_of_eq_of_le (Eq.symm ?_) k⟩
    · obtain ⟨l,rfl⟩ := (r i).reindex.surjective j
      dsimp only
      rw [word, ← (r i).degree, Equiv.symm_apply_apply]
      exact b l
    · refine Fintype.sum_equiv (r i).reindex _ _ (fun l => ?_)
      dsimp only
      rw [r.rank_eq, Equiv.symm_apply_apply]

omit r in
lemma lit {D ι : Type} {a b : Sheet M.N D} {h : Heading D ι}
    (rib : Rib a.box b.box) (e : a.tag = b.tag)
    (ha : Lit s h a) : Lit s h b := by
  rcases ha with ⟨⟨m,g⟩,ha⟩
  refine ⟨⟨m, ?_⟩, e ▸ ha⟩
  exact {
    approaches := by rw [← e]; exact g.approaches
    allowed := by rw [← rib.use_eq]; exact g.allowed
    term := by
      filter_upwards [g.term] with i hi j
      obtain ⟨k,rfl⟩ := (rib i).reindex.surjective j
      dsimp only
      rw [word, ← (rib i).degree, ← e]
      exact hi k
    regular := by rw [← rib.use_eq]; exact g.regular
    badge := rib.badge g.badge
    mass := by rw [← rib.weight_eq]; exact g.mass
  }

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Wall PIT Supply Peak Rees
open scoped Ac

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {B : Machine I} {x y : Pod S B}
    {v : Arena S B} {H : Heart} {K : Type}

private def cashable (p : Duo x y v) (h : ℚ) (a : Bracket x y) :=
  Bracket.Open p h a ∧
    ∀ j : Window h,
      PIT.Lit (v.turret.station v.wharf.st) v.head (Bracket.upper p a j)

private theorem label {p : Duo x y v} {j : ℚ} {a d : Bracket x y}
    (l : a.left = d.left) (r : a.right = d.right) :
    (Bracket.upper p a j).tag = (Bracket.upper p d j).tag := by
  dsimp [Bracket.upper, Bracket.tag]
  rw [l,r]

private theorem perm {p : Duo x y v} {h} {a d}
    (g : cashable p h a) (l : a.left = d.left) (r : a.right = d.right)
    (rib : Rib a.box d.box) : cashable p h d := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j => ?_⟩
  · rw [← l, ← r]
    exact rib.swarm g.1.swarm
  · obtain ⟨m,hm⟩ := g.1.badge
    exact ⟨m,rib.badge hm⟩
  · rw [← l, ← r]
    exact rib.swarm g.1.closed
  · rw [← l, ← r]; exact g.1.single
  · rw [← l]; exact g.1.left
  · rw [← r]; exact g.1.right
  · exact Rib.lit (fun i => rib i.2) (label l r) (g.2 j)


/-- Functoriality in the base and a same-tag payment property. -/
structure BaseLaw (p : Duo x y v) (b : Bourse x y H K) (h : ℚ) : Prop where
  pays {a d} (f : Lots a d) :
    Bracket.Open p h a → Bracket.Open p h d →
    a.left = d.left → a.right = d.right → b.pays a d f
  id {a} : Bracket.Open p h a →
    b.base.map (x := a) (y := a) (Tape.id B _) = aid _
  seq {a d e} (f : Lots a d) (g : Lots d e) :
    Bracket.Open p h a → Bracket.Open p h d → Bracket.Open p h e →
    b.pays a d f → b.pays d e g →
    b.base.map (x := a) (y := e) (Tape.seq f g) = b.base.map f ≫ₐ b.base.map g

variable [Serre.Available.{0}]

private theorem account {w : Kiosk B} {p : Duo x y v} {b : Bourse x y H K}
    {P : High v} {R : Crown v} {h : ℚ} (j : Window h)
    (l : w.Luminous p P R) (e : BaseLaw p b h) (g : b.Valid p P R) :
    Account b j (cashable p h) where
  perm := perm
  joint ok_a := g.joint j ⟨_,ok_a.1⟩
  pays f oa od := e.pays f oa.1 od.1
  natural {a d} f k oa od h₁ h₂ :=
    g.natural j k (a := ⟨a,oa.1⟩) (d := ⟨d,od.1⟩)
      ⟨f,e.pays _ oa.1 od.1 h₁ h₂,
        fun i => l.across (oa.2 i) (od.2 i) (label h₁ h₂)⟩
  id oa := e.id oa.1
  seq f g oa od oz := e.seq f g oa.1 od.1 oz.1

/-- Accounts from a single luminous duo and open kiosk lots. -/
theorem Day.banked {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Emission.Years A T}
    {d : Day S x} {q : Pass x} {v : Arena S d.M} {P : High v} {R : Crown v}
    {p : Duo (d.active q) d.y v} {b : Bourse (d.active q) d.y H K} {h c : ℚ}
    (j : Window h)
    (l : (d.kiosk q).Luminous p P R) (e : BaseLaw p b h) (g : b.Valid p P R)
    (ho : ∀ s a, d.positive q c s a → Bracket.Open p h (d.lot q s a)) :
    d.Banked q p b h j c := by
  refine ⟨_, account j l e g, fun s a u => ?_⟩
  have o := ho s a u
  exact ⟨⟨o,fun i => l.packet s a d.static i (o.live l.fits i)⟩, o⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
