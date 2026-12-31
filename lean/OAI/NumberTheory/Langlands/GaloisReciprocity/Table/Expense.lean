module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Patch

/-!
# Upgrading approximation bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

namespace Draft

variable {s : Song Q} {D E : W.Kiosk}

def Paid (x : Draft s D) (ε c : ℝ) : Prop :=
  ∀ C, D.Apx ε c (D.sf (x.cut C))

lemma Paid.push {x : Draft s D} {ε c} (h : x.Paid ε c)
    {u : D.Push E} (g : Campus.Saves D E u) :
    (x.push E u).Paid ε c := by
  intro C
  change E.Apx _ _ (E.sf (u.s (x.cut C)))
  rw [← u.f_sf]
  exact g (h C)

lemma Paid.mono {x : Draft s D} {ε c} (h : x.Paid ε c)
    (w : W.World) {ε'} (le : ε ≤ ε') : x.Paid ε' c :=
  fun C => w.relax _ (h C) (by simpa using le) le_rfl

lemma cheap (w : W.World) (x : Draft s D) {ε} (p : 0 < ε) :
    ∃ c, x.Paid ε c := by
  choose c g using fun C => w.cheap D (D.sf (x.cut C)) p
  obtain ⟨C,b⟩ := (Set.finite_range c).bddAbove
  exact ⟨C,fun d => w.relax _ (g d) (by simp) (b ⟨d,rfl⟩)⟩

lemma apx_iSup (w : W.World) {A : Type} [Finite A] (x : A → D.F.Single)
    {ε c} (h : ∀ d, D.Apx ε c (x d)) :
    D.Apx (Nat.card A * ε) (Nat.card A * c) (⨆ d, x d) := by
  classical
  have b (s : Finset A) : D.Apx (s.card * ε) (s.card * c) (s.sup x) := by
    induction s using Finset.induction_on with
    | empty => simpa using w.apx_bot D
    | @insert d s hd ih =>
      rw [Finset.card_insert_of_notMem hd,Finset.sup_insert,Nat.cast_add,Nat.cast_one,
        add_comm _ 1,add_mul,add_mul,one_mul,one_mul]
      exact w.apx_sup _ (h d) ih
  let := Fintype.ofFinite A
  rw [← Finset.sup_univ_eq_iSup,Nat.card_eq_fintype_card]
  exact b _

lemma Patched.paid {x y : Draft s D} {ε δ c b}
    (h : x.Patched y ε) (w : W.World) (g : x.Paid δ c)
    (flat : ∀ v, D.Apx 0 b (D.hf v)) :
    y.Paid (Nat.card s.A * δ + ε) (Nat.card s.A * (b+c)) := by
  intro C
  obtain ⟨f,e⟩ := h C
  refine w.relax D (x:=D.sf (x.patch f)) (ε:=Nat.card s.A * δ) ?_ ?_ le_rfl
  · have p d := w.apx_inf D (flat (f d)) (g {d})
    have z := apx_iSup w _ p
    rw [zero_add] at z
    unfold patch
    change D.Apx _ _ ((pb D.sf) _)
    rw [send_iSup]
    simp only [map_inf]
    exact z
  · rw [D.sf.dist_app]
    gcongr

end Draft

namespace Song.Sharp

variable {s : Song Q} (g : s.Sharp W)

include g

lemma fits (n) : ∃ D : W.Kiosk, ∃ x : Draft s D, x.Fits n := by
  obtain ⟨a,x,h⟩ := g.plays
  obtain ⟨X,e⟩ := Tour.reps s x
  obtain ⟨i,v⟩ := (h.fits e n).exists
  exact ⟨_,_,v⟩

variable [Finite R]

lemma cheaper {ε} (p : 0 < ε) :
    ∃ n c, ∀ (E : W.Kiosk) (y : Draft s E), y.Fits n →
      ∃ (J : W.Kiosk) (u : E.Push J), Campus.Saves E J u ∧ (y.push J u).Paid ε c := by
  have := g.nonempty
  have cp : (0 : ℝ) < Nat.card s.A := by exact_mod_cast Nat.card_pos (α:=s.A)
  obtain ⟨n,f⟩ := g.patching (half_pos p)
  obtain ⟨D,x,h⟩ := g.fits n
  obtain ⟨c,e⟩ := Draft.cheap g.world x (div_pos (half_pos p) cp)
  obtain ⟨b,k⟩ := g.world.horiz
  refine ⟨n,Nat.card s.A * (b+c), fun E y hy => ?_⟩
  obtain ⟨J,z,l,r⟩ := combo g.world D E
  refine ⟨J,z.r,r,?_⟩
  have u := (f D E J z x y h hy).paid g.world (e.push l) (k J)
  rwa [mul_div_cancel₀ _ cp.ne',add_halves] at u

lemma sequence :
    ∃ (a : Tour W) (x : ∀ i, Draft s (a.d i)), (∀ i, (x i).Fits i) ∧
      ∀ ε, 0 < ε → ∃ c, ∀ᶠ i in late, (x i).Paid ε c := by
  choose n c h using fun i => g.cheaper (tol_pos i)
  have b (i m : ℕ) : ∃ (D : W.Kiosk) (y : Draft s D), y.Fits m ∧
      ∀ k < i, y.Paid (tol k) (c k) := by
    induction i generalizing m with
    | zero =>
      obtain ⟨D,y,f⟩ := g.fits m
      exact ⟨D,y,f,fun k l => by omega⟩
    | succ i ih =>
      obtain ⟨D,y,f,p⟩ := ih (max m (n i))
      obtain ⟨J,u,r,q⟩ := h i D y (f.mono (le_max_right ..))
      refine ⟨J,_,(f.mono (le_max_left ..)).push J u,fun k l => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with le | rfl
      · exact (p k le).push r
      · exact q
  choose D x f p using fun i => b i i
  refine ⟨⟨D⟩,x,f,fun ε h => ?_⟩
  obtain ⟨k,l⟩ := tol_small h
  refine ⟨c k,?_⟩
  filter_upwards [UFrame.omega_le_atTop (eventually_gt_atTop k)] with i hi
  exact (p i k hi).mono g.world l.le

end Song.Sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
