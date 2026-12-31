module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Delta
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Loaf
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Credit

/-!
# One inner trace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology

variable {I : Type}

structure Fountain (U : UFrame I) (N : I → Ac.{0}) [∀ i, Tensor (N i)]
    (p : Delta) (T : Tray) (F : Face) (ar : Badges → ℕ+) where
  σ : ℕ → (Col → ℝ) → ℝ
  c : ∀ i, Cost (N i)
  r : I → RateCard
  w : ∀ i, Weave (N i) Badge
  w₀ : ∀ i, Weave (N i) Badge
  cold : Badges → Prop
  stock : ∀ᶠ i in U.f, Stock T.badges (c i) (w i)
  keeps : ∀ᶠ i in U.f, Keeps cold (w i) (w₀ i)
  old : Oracle U (T.shelf F) p.old r c w₀ σ
  yield : Soot.Yield U (T.shelf F) p.t r c w ar σ
  modulus : ∀ s ∈ F.slots, ∀ y z, 0 ≤ y → (∀ c, y c ≤ p.H) →
    0 ≤ z → (∀ c, z c ≤ p.ξ) → |σ s (y + z) - σ s y| ≤ p.ε

def fanCost (n : ℕ) : ℕ := n + Fintype.card (Edge (Fin n))

namespace Fountain

variable {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
  {p : Delta} {T : Tray} {F : Face} {ar : Badges → ℕ+}
variable (d : Fountain U N p T F ar)
variable {s : ℕ} {x : Badge} {L : Face} {b : Cell Badge} {Y Z : Badges}

def rank (Y : Badges) (i) := (d.c i).rank ((d.w i).b.v Y)

def wage (x : Badge) : Wage I := ⟨fun i => (d.r i).rate x,fun _ => RateCard.pos ..⟩

lemma prices : T.Prices U d.r := fun _ a _ b => d.old.core.speed a b

lemma sorted : ∀ᶠ i in U.f, (d.r i).Sorted T := d.prices.sorted

lemma wage_eq (h : Hit T F s x Y) : ∀ᶠ i in U.f, (d.r i).unit Y = (d.wage x).num i :=
  d.sorted.mono fun _ => h.unit

lemma unary (h : Hit T F s x Y) :
    Tendsto (fun i => d.rank Y i / (d.wage x).num i) U.f (𝓝 (d.σ s (width Y))) := by
  apply (d.old.core.rank h.toUnary).congr'
  filter_upwards [d.wage_eq h,d.keeps] with i h k
  rw [h,rank,k.book]

open scoped Ac in
def wheel (a : Cell Badge) (i) : Spigot ((d.w i).v a) :=
  letI : Nonempty (Spigot ((d.w i).v a)) := ⟨tUnit _,0⟩
  Classical.epsilon fun v => v.Rotor (d.c i).rank

lemma wheel_rotor (a) : ∀ᶠ i in U.f, (d.wheel a i).Rotor (d.c i).rank :=
  d.stock.mono fun _ h => Classical.epsilon_spec (h.workshop.supply _)


variable {v : Tow p T F ar s x L b}

def toll (Y : Badges) (b : Cell Badge) (i) :=
  (d.c i).loss ((d.w i).gate Y b (d.wheel b i))

lemma toll_low (h : v.Pool Y) :
    ∀ᶠ i in U.f, d.toll Y b i ≤ p.ε * (d.wage x).num i := by
  have g := d.yield.gate _ _ _ p.pos p.epos v.pos
    _ _ _ _ _ _ v.matches_ar v.fee h.hit.toUnary h.appends
    (v.cap.trans p.covers.2.1) h.upto v.slack v.thin
  filter_upwards [d.wage_eq h.hit,d.wheel_rotor b,g] with i e r g
  rw [← e]
  exact g _ r

lemma tab_toll (h : v.Pool Y) :
    Tab U (d.wage x) (d.toll Y b) p.ε := Tab.make (d.toll_low h)

def free (a : Cell Badge) (i) := null (d.w i) (d.c i) a

def extra (b : Cell Badge) (Z) (i) := d.free (raised Z b) i - d.rank Z i

lemma ray_gain (h : v.Pool Z) {m} (e : width Z = ray L m) (n : 0 ≤ m) (k : m ≤ p.H) :
    Tab U (d.wage x) (d.extra b Z) p.ε := by
  let a := v.price - v.t.debt b.G
  have e' : Tab U (d.wage x) (d.free (raised Z b))
      (d.σ s (ray L m + ray L a)) := by
    rw [←ray_add]
    unfold a
    rw [← add_sub_assoc]
    exact Tab.of_norm (d.wage_eq h.central)
      (d.yield.fee (d := raised Z b) v.matches_ar (h.fee e n))
  refine (e'.sub (d.unary h.hit)).mono ?_
  rw [e]
  exact (abs_le.mp (d.modulus _ h.hit.active _ _
    (ray_nonneg n) (ray_le k p.hpos.le)
    (ray_nonneg (v.pos.le.trans v.slack)) (ray_le v.excess p.xpos.le))).2

variable {j : Fin p.n → Badges} (g : v.Spout Z j) (s' : ∀ i, d.cold (j i))
include g s'

lemma square :
    Tab U (d.wage x) (fun i => ((d.w i).square Z (univ.image j) j).null (d.c i)
      - d.rank Z i) 0 := by
  have e := Tab.of_norm (d.wage_eq g.hit) (d.old.core.cube g.square)
  have e := e.sub (d.unary g.hit)
  rw [sub_self] at e
  exact e.of_le (d.keeps.mono fun i h => by rw [h.square Z _ s'])

lemma emit (l) :
    Tab U (d.wage x) (fun i =>
      (d.c i).loss ((d.w i).emit (Z ∪ b.A) (Z ∪ b.A ∪ j l) {j l} (j l) false)) 0 := by
  have k := g.toPool.central
  have e := Tab.of_norm (d.wage_eq k)
    (d.old.core.emit k.toUnary (g.unary l) (k.lags (g.low l)) (g.disjoint l))
  exact e.of_le (d.keeps.mono fun i h => by rw [h.emit_loss (s' l)])

lemma gain [Couple] :
    Tab U (d.wage x) (d.extra b Z) (fanCost p.n * p.ε) := by
  let l : Fin p.n := ⟨0,p.old.size_pos⟩
  have u := Tab.count (fun i => d.ray_gain (g.single i) (g.level i)
    (Rat.cast_nonneg.mpr (tower_pos _).le) g.bound)
  have t := Tab.count (fun e : Edge (Fin p.n) => d.tab_toll (g.double e.ne))
  have q := (((d.square g s').add u).add t).add
    ((d.emit g s' l).repeat_n (Fintype.card (Bits b.G)))
  simp only [Fintype.card_fin,mul_zero,add_zero,zero_add] at q

  rw [fanCost,Nat.cast_add,add_mul]
  refine q.of_le ?_
  filter_upwards [d.stock,d.wheel_rotor b] with i k r
  exact (Couple.coupling k).square g.liftable g.injective g.pairs _ r.rank l

lemma ceiling [Couple] {β} (h : fanCost p.n * p.ε < β) :
    ∀ᶠ i in U.f,
      (d.c i).rank ((d.w i).v (raised Z b)) - d.rank Z i ≤ β * (d.r i).rate x := by
  filter_upwards [d.stock, (d.gain g s').eventually h] with i k l
  exact (sub_le_sub_right (k.le_null g.toPool.fits) _).trans l

omit g s'
lemma floor {a f : Cell Badge} (h : v.Pool a.A)
    (k : Join a b f) (m : f.Fits T.badges) :
    ∀ᶠ i in U.f,
      credit (d.c i) (d.w i) a - p.ε * (d.r i).rate x ≤ credit (d.c i) (d.w i) f ∧
      Tall (d.c i) ((d.w i).mult a b f)
        (credit (d.c i) (d.w i) a - p.ε * (d.r i).rate x) := by
  filter_upwards [d.stock, d.toll_low h,d.wheel_rotor b] with i n l r
  obtain ⟨u,t⟩ := cash n k m _ r.rank
  exact ⟨(sub_le_sub_left l _).trans u,t.mono (sub_le_sub_left l _)⟩

end Fountain

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

