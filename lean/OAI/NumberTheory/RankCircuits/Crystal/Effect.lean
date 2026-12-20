module
public import OAI.NumberTheory.RankCircuits.Crystal.Bead

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Sheet
open Series

variable {s : Sheet} [Clean s]

/-- Effect of a map, with prescribed target pole a and existential
source pole b in pullback direction. -/
def Effect (a : s.Pole) (x : s.G → s.G) (n D C : ℕ) :=
  ∃ b, ∀ d < s.M^2, (crystal b).Pull d x ((crystal a).soft n) (d*D+C)

variable {a a' : s.Pole} {x y : s.G → s.G} {n D C D' C' : ℕ}

theorem Effect.inflate (hx : Effect a x n D C) (d : D ≤ D') (c : C ≤ C') :
    Effect a x n D' C' :=
  let ⟨b,h⟩ := hx
  ⟨b,fun i hi => (h i hi).inflate (Nat.add_le_add (Nat.mul_le_mul_left _ d) c)⟩

theorem effect_id (a : s.Pole) : Effect a id n 1 0 :=
  ⟨a,fun d _ => by rw [mul_one,add_zero];exact pull fun h => h.soft⟩

theorem effect_of_coord {u : ℕ} (b : s.Pole)
    (hx : ((crystal a).soft n).Fr u (s.X b ∘ x))
    (hy : ((crystal a).soft n).Fr u (s.Y b ∘ x))
    (hz : ((crystal a).soft n).Fr u (s.bead b ∘ x))
    (sharp : ((crystal a).soft 1).Fr (D+D) (s.X b ∘ x))
    (hc : n*(u+(D+D)) + u + n*u ≤ C) :
    Effect a x n D C := by
  refine ⟨b,fun d hd => ?_⟩
  refine ((center_pull_sharp hd hx hy sharp).adjoin (bead_low _) hz).inflate ?_
  simp only [smul_eq_mul]
  omega

theorem Effect.diag (hx : Effect a x n D C) (hy : Effect a y n D' C') :
    ∃ b c, ∀ i j, i < s.M^2 → j < s.M^2 →
      (stone b c).Pull (i,j) (fun t => (x t,y t)) ((crystal a).soft n)
        (i*D+C+(j*D'+C')) :=
  let ⟨_,hx⟩ := hx; let ⟨_,hy⟩ := hy
  ⟨_,_,fun i j hi hj => (hx i hi).tensor (hy j hj)⟩

theorem Effect.pair (hx : Effect a x n D C) (hy : Effect a' y n D' C') :
    ∃ b c, ∀ i j, i < s.M^2 → j < s.M^2 →
      (stone b c).Pull (i,j) (fun t : s.GG => (x t.1,y t.2)) ((stone a a').soft n)
        (i*D+C,j*D'+C') := by
  obtain ⟨b,hx⟩ := hx
  obtain ⟨c,hy⟩ := hy
  refine ⟨b,c,fun i j hi hj => ?_⟩
  have h := ((hx i hi).trans (pull_fst (T:=crystal a') (e:=0)).soft).tensor
    ((hy j hj).trans (pull_snd (d:=0)).soft)
  rwa [Prod.mk_add_mk,add_zero,zero_add] at h

variable [Full s] [Finite s.G]

theorem Effect.combine {r m : ℤ} {i j d e : ℕ}
    (hx : Effect a x n D C) (hy : Effect a y n D' C')
    (ilo : 6*r^2+3 ≤ i) (jlo : 6*m^2+3 ≤ j)
    (hi : i < s.M^2) (hj : j < s.M^2)
    (b : s.Pole)
    (sharp : ((crystal a).soft 1).Fr (d+d)
      (s.X b ∘ s.combine r m ∘ (fun t => (x t,y t))))
    (cost : let u := i*D+C+(j*D'+C')
            n*(u+(d+d)) + u + n*u ≤ e) :
    Effect a (s.combine r m ∘ (fun t => (x t,y t))) n d e := by
  obtain ⟨b1,b2,h⟩ := hx.diag hy
  have k := h i j hi hj
  have v := (stone_pull b1 b2 i j).trans k
  have tx : s.Tile 2 (s.X b) := by simpa using (Clean.x b).mild.tile
  have ty : s.Tile 3 (s.Y b) := by simpa using (Clean.y b).mild.tile
  have bal : (-r)*m+r*m=0 := by ring
  have rp := sq_nonneg r
  have mp := sq_nonneg m
  refine effect_of_coord b
    ((Tile.combine (l:=2) tx (-r) m bal ?_ ?_).pull v)
    ((Tile.combine (l:=3) ty (-r) m bal ?_ ?_).pull v)
    ((bead_combine b1 b2 b r m ?_ ?_).pull k) sharp cost
  all_goals try rw [neg_sq]
  all_goals omega

theorem Effect.probe {r m : ℤ} {i j l : ℕ} {t}
    (hx : Effect a x n D C) (hy : Effect a' y n D' C')
    (ht : s.Tile l t) (r' m' : ℤ)
    (bal : r'*m'+r*m=0)
    (ilo : (r'^2+r^2)*l+2 ≤ i) (jlo : (m'^2+m^2)*l+2 ≤ j)
    (hi : i < s.M^2) (hj : j < s.M^2) :
    ((stone a a').soft n).Fr (i*D+C,j*D'+C')
      (t ∘ s.combine r m ∘ (fun t => (x t.1,y t.2))) :=
  let ⟨b,c,h⟩ := hx.pair hy
  (ht.combine r' m' bal ilo jlo).pull ((stone_pull b c i j).trans (h i j hi hj))

theorem Effect.bead
    (hx : Effect a x n D C) (hy : Effect a' y n D' C')
    (hm : 5 < s.M^2) (c : s.Pole) :
    ((stone a a').soft n).Fr (5*D+C,5*D'+C')
      (fun t => s.bead c (x t.1 + y t.2)) := by
  obtain ⟨b,b',h⟩ := hx.pair hy
  simpa [Sheet.combine,Function.comp_def] using
    (bead_combine b b' c 1 1 (by decide) (by decide)).pull (h 5 5 hm hm)

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
