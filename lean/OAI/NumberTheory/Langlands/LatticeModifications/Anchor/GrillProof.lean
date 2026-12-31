module

public import OAI.NumberTheory.Langlands.LatticeModifications.Grill
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.PoseRectangle

/-!
# Grilling receipts and reading twins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Filter
namespace Anchor

private lemma inside {v : Venue l y} {A B D : Badges}
    {P : v.Pose A.slots} {Q : v.Pose B.slots} {R : v.Pose D.slots}
    (h : CatWords A B D) (ha : R.Projects P) (hb : R.Projects Q) {x m} :
    R.Inside x m D ↔ P.Inside x m A ∧ Q.Inside x m B := by
  constructor
  · exact fun d => ⟨ha.inside d h.left,hb.inside d h.right⟩
  rintro ⟨a,b⟩ t ht
  rcases Finset.mem_union.mp (h.eq.ge ht) with hx|hx
  · exact (ha.offset t hx).symm ▸ a _ hx
  · exact (hb.offset t hx).symm ▸ b _ hx

private lemma zone {v : I → Venue l y} {j : ℕ} {f : Fleck v j}
    {A : Badges} {Z : Finset ℕ} {i t}
    {P : (v i).Pose A.slots} {R : (v i).Pose Z}
    (h : R.Projects P) (hj : j ∈ A.slots) :
    f.Zone i t R ↔ f.Zone i t P := by
  constructor
  · rintro ⟨_,hx⟩; exact ⟨hj,(h.pair ⟨j,hj⟩) ▸ hx⟩
  · rintro ⟨_,hx⟩; exact ⟨h.slots hj,(h.pair ⟨j,hj⟩).symm ▸ hx⟩

variable [GenericKit.{0}]
variable {K : LabelKit} {R : RateAtlas K}

namespace Stage

variable (g : Stage R p I) (r : Station I l y)
    {X Y A : Badges}

structure Split (h : CatWords X Y A) where
  pair : Aerial.Pairing (g.cap r X).aerial (g.cap r Y).aerial (g.cap r A).aerial
  top (u v) : pair.top u v = g.rect r h u v
  rectangle {U : UFrame I} {L M N} :
    (∀ᶠ i in U.f, ∀ x y z, (z : r.poses A i).Projects x → z.Projects y →
      (⟨i,z⟩ ∈ N ↔ ⟨i,x⟩ ∈ L ∧ ⟨i,y⟩ ∈ M)) →
    Capsule.Rectangle (g.cap r X) (g.cap r Y) (g.cap r A) U pair L M N

theorem Vocally.split [VelocityKit.{0}] {g : Stage R p I} (hg : g.Vocally)
    (h : CatWords X Y A) (d : Disjoint X.slots Y.slots) : Nonempty (g.Split r h) := by
  obtain @⟨C,_,_,_,_,_,_,_,D,G⟩ := g
  change ∀ i, ∃ q : Vocalist R p (C i), q.vox = D i at hg
  choose q e using hg
  have := funext e
  subst D
  refine ⟨⟨r.capsulePair q G ⊤ h d,?_,r.capsuleRectangle q G ⊤ h d _ _ _ _⟩⟩
  intro u v
  funext i
  exact (q i).rep.genericPair (r.joinLab R ⊤ h i) (u i) (v i)

end Stage

variable {a : S.QuakeShape}
variable {b : Banner l a} {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}
  {P : Printer b g r X Y}

namespace Printer.Offers

open CategoryTheory.Langlands

variable [Serre.Available.{0}] {U : UFrame I} {v : Viewport U}

variable (s : P.Offers U)
  (part : Partition b.x b.z X Y A)
  (w : g.Split r part.cat)
  {d : b.Plaint r.v}

private lemma rectangle (read : b.Reads d.port) (near : b.Nears U d.c)
    (f : Fire v b.j) :
    Capsule.Rectangle (g.cap r X) (g.cap r Y) (g.cap r A) U w.pair
      ((s.red read near).field f) ((s.blue read near).field f) (d.twin A v f.d) := by
  refine w.rectangle (Eventually.of_forall fun i x y z hx hy => ?_)
  change (_ ∧ Fleck.Zone _ i _ z ∧ Fleck.Zone _ i _ z) ↔
    (Fleck.Zone _ i _ x ∧ _) ∧ (Fleck.Zone _ i _ y ∧ _)
  rw [inside part.cat hx hy,zone hx (by simp [part.left]),zone hy (by simp [part.right])]
  tauto

private lemma coupon (read : b.Reads d.port) (near : b.Nears U d.c) (q : Fare) :
    (s.red read near).coupon (s.blue read near) w.pair q =
      P.receipt part d.port q d.c :=
  w.top _ _

variable [∀ i, StarTensor (g.C i)] [∀ i, WindowTensor (g.C i)]
   [∀ i, Subsingleton (Eval (g.C i))] [U.CI]

variable (hc : g.Valid r U A)

private lemma sold (read : b.Reads d.port) (near : b.Nears U d.c)
    (f : Fire v b.j) :
    (g.cap r A).Sold hc v (d.twin A v f.d) f.heat
      ((s.red read near).spark (s.blue read near) f w.pair) :=
  Coal.spark_sold _ _ f hc (s.rectangle part w read near f)


variable [VelocityKit.{0}]

include s

/-- Finite receipts cover all readings in a Cartesian box. -/
lemma twin_cover (voc : g.Vocally) (read : b.Reads d.port) (near : b.Nears U d.c)
    (f : Fire v b.j) {G} (grid : GridSet f.j b.j G) :
    (g.cap r A).Supplied hc v (d.twin A v f.d) f.heat (G.sup fun q =>
      ((g.cap r A).sound v).tube v.W (P.receipt part d.port q d.c) f.heat) := by
  obtain ⟨w⟩ := voc.split r part.cat part.apart
  apply (s.sold part w hc read near f).covers.up
  refine (Coal.spark_le _ _ f w.pair grid).trans ?_
  exact Finset.sup_mono_fun fun q _ => by rw [s.coupon part w read near q]; exact le_rfl

/-- The through rectangle covers the shorter tube. -/
lemma sale_le (voc : g.Vocally) (read : b.Reads d.port) (near : b.Nears U d.c)
    (f : Fire v b.j) (fit : d.q.Fits f.j) {h : ℝ} (le : h ≤ (f.j-d.q.1-d.q.2)*f.d)
    {G} (supplied : (g.cap r A).Supplied hc v (d.twin A v f.d) f.heat G) :
    ((g.cap r A).sound v).tube v.W (P.sale part d) h ≤ G := by
  obtain ⟨w⟩ := voc.split r part.cat part.apart
  apply le_trans _ ((s.sold part w hc read near f).le supplied)
  unfold Printer.sale
  rw [← s.coupon part w read near]
  exact (s.red read near).coupon_le (s.blue read near) f w.pair fit le

omit [U.CI] [∀ i, StarTensor (g.C i)] [∀ i, WindowTensor (g.C i)] in
lemma rate (voc : g.Vocally) (gd : d.Valid U) (v : Viewport U) :
    ∃ z, ((g.cap r A).sound v).Rate (P.sale part d) z := by
  obtain ⟨w⟩ := voc.split r part.cat part.apart
  unfold Printer.sale
  rw [← s.coupon part w gd.reads gd.nears]
  exact ⟨_,Coal.coupon_rate _ _ w.pair gd.fits.left gd.fits.right⟩

lemma grills (voc : g.Vocally) (ord : a.Ordinary) (nat : b.Native) :
    P.Grills part hc := by
  intro d Ω gd v vm
  refine ⟨s.rate part voc gd.toValid v,?_⟩
  intro j t h hj fit ht le G cov
  let f : Fire v b.j := ⟨t,j,vm,ht,fit.1.trans fit.left.2,hj⟩
  exact s.sale_le part hc voc gd.reads gd.nears f fit le
    (cov.subdomain (gd.twin ord nat s.same part.slots vm ht))

end Printer.Offers

theorem grillTheorem [VelocityKit.{0}] [Serre.Available.{0}] : GrillTheorem :=
  fun ord nat voc s part hc => s.offers.grills part hc voc ord nat

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
