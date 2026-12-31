module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lights.Fleet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Retain

/-!
# Coarse label grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Finset Incidence
open scoped Classical

variable {F K : Type} [Field F] [NumberField F]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {i : ClosureHom ℚ F} {R : Rows (AbsGal F) K}
  {H : OpenSubgroup (AbsGal F)} {k : ℕ} {a : AbsGal F}
  {P : FinPlace F → Prop} {p : Pace} {n : ℕ}

structure Berth (t : Lights i R H k) (p : Pace) (n : ℕ) where
  gap : p.s+1 ≤ n
  b : Port p (t.L n)
  makes : b.Makes
  little : ((t.L (p.s+1)).d : ℝ) ≤ p.R
  clean : t.Clean p
  room : Room p (t.L 0).d (t.L (p.s+1)).d
  sharp : Sharp R H p

namespace Berth

open ArithmeticGeometry.Langlands

variable {t : Lights i R H k} (r : Berth t p n)

/-- Dropping fine to coarse labels. -/
def drop := GField.res (t.mono r.gap)

theorem down (g : AbsGal F) :
    r.drop (badge i (t.L n) g) = badge i (t.L (p.s+1)) g :=
  GField.res_proj ..

def pier (x : (t.L (p.s+1)).G) := univ.filter (fun g => r.drop g = x)

theorem pier_mem {x g} : g ∈ r.pier x ↔ r.drop g = x := by simp [pier]

theorem density (x) :
    (r.pier x).card / (Nat.card (t.L n).G : ℝ) =
      1 / Fintype.card (t.L (p.s+1)).G := by
  rw [Nat.card_eq_fintype_card,div_eq_div_iff (by positivity) (by positivity),one_mul]
  have eq (y) : (r.pier y).card = (r.pier x).card := by
    obtain ⟨g,e⟩ : ∃ g, r.drop g = x*y⁻¹ := GField.surjective_res _ _
    refine card_bij' (fun h _ => g*h) (fun h _ => g⁻¹*h) ?_ ?_ (by simp) (by simp) <;>
      simp +contextual [pier_mem,e]
  have hh := sum_fiberwise_of_maps_to (s:=univ) (g:=r.drop) (fun _ _ => mem_univ _)
    (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at hh
  rw [←hh]
  change _ = ∑ y, ((r.pier y).card : ℝ)
  -- avoid rewriting reflexively
  calc
    _ = ∑ _ : (t.L (p.s+1)).G, ((r.pier x).card : ℝ) := by simp [mul_comm]
    _ = _ := sum_congr rfl fun y _ => by rw [eq y]

theorem pier_many (x) : Many p (r.pier x) := by
  rw [Many,r.density,one_div,←Nat.card_eq_fintype_card,GField.card_G]
  exact inv_anti₀ (by exact_mod_cast (t.L (p.s+1)).d_pos) r.little

theorem pier_reg (x) : RegularSet (t.L n) p.R (r.pier x) :=
  ⟨_,t.mono r.gap,r.little,fun g h e =>
    by rw [pier_mem,pier_mem,show r.drop g = r.drop h from e]⟩

/-- Destination: labels fixing F. -/
def portico := univ.filter
  (fun g => r.drop g ∈ Set.range (badge i (t.L (p.s+1))))

theorem to_portico (g : AbsGal F) : badge i (t.L n) g ∈ r.portico :=
  mem_filter.mpr ⟨mem_univ _,g,(r.down g).symm⟩

theorem of_portico {g} (m : g ∈ r.portico) : ∃ x, badge i (t.L n) x = g := by
  obtain ⟨-,h,e⟩ := mem_filter.mp m
  exact LField.exists_of_res_eq (t.over _) (t.mono r.gap) e.symm

def rep (_r : Berth t p n) (g : (t.L n).G) := Classical.epsilon (fun x => badge i (t.L n) x = g)

theorem represented {g} (m : g ∈ r.portico) : badge i (t.L n) (r.rep g) = g :=
  Classical.epsilon_spec (r.of_portico m)

theorem sub {g} (x : AbsGal F) (m : g ∈ r.pier (badge i _ x)) :
    g ∈ r.portico :=
  mem_filter.mpr ⟨mem_univ _,x,(r.pier_mem.mp m).symm⟩

theorem sub_one : r.pier 1 ⊆ r.portico :=
  fun _ m => r.sub 1 (by simpa using m)

theorem portico_many : Many p r.portico :=
  le_trans (r.pier_many 1)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card r.sub_one)) (Nat.cast_nonneg _))

theorem portico_reg : RegularSet (t.L n) p.R r.portico :=
  ⟨_,t.mono r.gap,r.little,fun g h e =>
    by simp [portico,show r.drop g = r.drop h from e]⟩

theorem run : Run p r.b.P (RegularSet _ p.R) r.portico :=
  (r.makes _ _ r.portico_many r.portico_reg (r.pier_many 1)).1

def label (w : r.b.s) := r.drop (w.val.arFrob ℚ)

/-- A lot of mass useful for reassembly. -/
def Lot (P : FinPlace F → Prop) (s : Finset r.b.s) : Prop :=
  (∀ w ∈ s, Live p r.b.P w ∧ P (t.ground w.val) ∧
    ∀ g ∈ r.pier 1, r.b.P.frob w g ∈ r.portico) ∧
  10 / p.R ≤ ∑ w ∈ s, mass r.b.P w

theorem via {w : r.b.s} (h : t.Ticket a w.val)
    (g) (hg : g ∈ r.pier 1) : r.b.P.frob w g ∈ r.portico := by
  obtain ⟨x,e,-⟩ := h
  obtain ⟨y,rfl⟩ := r.of_portico (r.sub_one hg)
  rw [r.b.frob,←e,←map_mul]
  exact r.to_portico _

theorem negative (warm : Warm H a P p.T (Real.exp (-p.η)) false) :
    ∃ s, r.Lot (fun v => ¬ P v) s := by
  obtain ⟨s,hs,m⟩ := t.fleet r.clean r.b warm
  refine ⟨s,fun w hw => ?_,
    (r.room.mass (by exact_mod_cast (t.L (p.s+1)).d_pos)).trans m⟩
  obtain ⟨live,no,ticket⟩ := hs w hw
  exact ⟨live,by simpa using no,r.via ticket⟩

theorem positive (warm : ∀ m, Warm H (R.frame m) P p.T (Real.exp (-p.η)) true) :
    ∃ g : R.ι → AbsGal F, ApproxBasis (R.row ∘ g) p.s ∧
      ∀ m, ∃ s, r.Lot P s ∧ ∀ w ∈ s, r.label w = badge i _ (g m) := by
  choose s hs mass using fun m => t.fleet r.clean r.b (warm m)
  obtain ⟨g,basis,great⟩ := retain r.sharp (badge i (t.L (p.s+1))) (by
    rw [←Nat.card_eq_fintype_card,GField.card_G]
    exact r.room) s r.label _ (by
      intro j w hw
      obtain ⟨x,e,cos⟩ := (hs j w hw).2.2
      exact ⟨x,(r.down x).symm.trans (congrArg r.drop e),cos⟩) mass (by
        intro j x
        refine (r.run.cap (r.pier x) (r.pier_many _) (r.pier_reg _) 1 _
          (fun w hw => ?_)).trans ?_
        · obtain ⟨hw,lab⟩ := mem_filter.mp hw
          rw [r.b.frob,mul_one,r.pier_mem]
          exact ⟨(hs j w hw).1,lab⟩
        · rw [r.density,mul_one_div])
  refine ⟨g,basis,fun m => ?_⟩
  obtain ⟨j,v⟩ := great m
  refine ⟨_,⟨fun w hw => ?_,v⟩,fun w hw => (mem_filter.mp hw).2⟩
  obtain ⟨live,ok,ticket⟩ := hs j w (mem_filter.mp hw).1
  exact ⟨live,ok.mpr rfl,r.via ticket⟩

end Berth

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
