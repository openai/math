module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Stand

/-!
# Family packet bound from the frame estimate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable {X Y Z : Estate C V P v K F}

namespace Stand
variable (x : Stand f X A) (a : X.Switch) (p : x.Cuts a) {s : Set (ι → ℝ)}
  (hs : MeasurableSet s) {d} (hd : f.b A = d)

def probe : X.Probe e f.y d o.z A where
  pos := x.price
  b_pos := x.pos
  wide := hd ▸ f.wide x.pos
  slit := {x.slit with test := by rw [← hd]; exact x.slit.test}
  power := a
  cut := p.val ⊔ (x.screen a).mask sᶜ
  layer := by
    apply (x.endpoints a).subset
    exact ⟨p.property.1.trans le_sup_left, sup_le p.property.2 ((x.screen a).le_hi hs.compl)⟩

lemma probe_mask :
    ((x.probe a p hs hd).spec 0).mask (o.canvas ⁻¹' s)ᶜ ≤ (x.probe a p hs hd).cut :=
  show (x.screen a).mask sᶜ ≤ p.val ⊔ (x.screen a).mask sᶜ from le_sup_right

lemma probe_cost :
    (x.screen a).cost p.val s = (x.probe a p hs hd).cost (o.canvas ⁻¹' s) := by
  change _ = (x.lit a).cost (p.val ⊔ (x.screen a).mask sᶜ) _
  rw [← (x.shows a).cost _ hs]
  change _ = (x.screen a).cost (p.val ⊔ (x.screen a).mask sᶜ) s
  rw [Screen.cost, Screen.cost, (elen _).eGap_sup_left _ le_rfl]
end Stand

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

variable {t : Tolerance} {Q : Aperture ι}

open scoped Pointwise

lemma probe_test {s} (hs : X.Couple Y Z s)
    (x : Stand f X A) (y : Stand f Y B) (z : Stand f Z (A+B))
    (a : X.Switch) (b : Y.Switch) (c : Z.Switch)
    (j : a.gain.Feeds b.gain c.gain)
    (p : x.Cuts a) (q : y.Cuts b) (r : z.Cuts c)
    (hp : (trio a b c s j).Test p.val q.val r.val)
    {S T R : Set (ι → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hR : MeasurableSet R) (he : S + T = R) :
    (x.probe a p hS rfl).Test (y.probe b q hT rfl) (z.probe c r hR (f.b_add A B)) s := by
  refine ⟨j, ?_⟩
  have hu := (trio_splits a b c j hs x y z).support hS hT hR.compl
    (he.symm ▸ disjoint_compl_right)
  change (trio a b c s j).Test (p.val ⊔ (x.screen a).mask Sᶜ) (q.val ⊔ (y.screen b).mask Tᶜ)
    (r.val ⊔ (z.screen c).mask Rᶜ)
  let M := (trio a b c s j).ram
  exact M.inf (loosen M hp le_sup_left le_sup_left le_rfl)
    (loosen M hu le_sup_right le_sup_right le_rfl)

section
variable {n : Type} [Fintype n] [Nonempty n]
  {X Y : n → Estate C V P v K F} {s : ∀ i, Aerial.Sends (X i).air (Y i).air Z.air}


lemma span (hs : ∀ i, (X i).Couple (Y i) Z (s i)) (hf : Frame o.z Q t X Y Z s)
    (x : ∀ i, Stand f (X i) A) (y : ∀ i, Stand f (Y i) B) (z : Stand f Z (A+B))
    (a : ∀ i, (X i).Switch) (b : ∀ i, (Y i).Switch) (c : Z.Switch)
    (j : ∀ i, (a i).gain.Feeds (b i).gain c.gain)
    (p : ∀ i, (x i).Cuts (a i)) (q : ∀ i, (y i).Cuts (b i)) (r : z.Cuts c)
    (hp : ∀ i, (trio (a i) (b i) c (s i) (j i)).Test (p i).val (q i).val r.val)
    {u w : ι → ℝ} {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hlt : h < t.δ * g)
    (hu : (o.shape Q).packet u g ⊆ interior (simplex 1 A))
    (hw : (o.shape Q).packet w h ⊆ interior (simplex 1 B)) :
    Pass t (fun i => ((x i).screen (a i)).cost (p i).val ((o.shape Q).packet u g))
      (fun i => ((y i).screen (b i)).cost (q i).val ((o.shape Q).packet w h))
      ((z.screen c).cost r.val ((o.shape Q).packet (u+w) (g+h))) := by
  have hS := packetMeas (o.shape Q) u g
  have hT := packetMeas (o.shape Q) w h
  have hR := packetMeas (o.shape Q) (u+w) (g+h)

  rw [funext fun i => (x i).probe_cost _ (p i) hS rfl,
    funext fun i => (y i).probe_cost _ (q i) hT rfl,
    z.probe_cost _ r hR (f.b_add A B),
    o.preShape, o.preShape, o.preShape, map_add]
  refine hf z.hd _ _ _ (fun i =>
    probe_test (hs i) _ _ _ _ _ _ (j i) _ _ _ (hp i) hS hT hR (packetAdd _ _ _ hg.le hh.le))
    _ _ _ _ hg hh hlt (o.shape_fits hu) (o.shape_fits hw) ?_ ?_ ?_
  · intro i; rw [← o.preShape]; exact Stand.probe_mask ..
  · intro i; rw [← o.preShape]; exact Stand.probe_mask ..
  · rw [← map_add, ← o.preShape]; exact Stand.probe_mask ..

end

lemma trio_single {s} (hs : X.Couple Y Z s)
    (hf : Frame o.z Q t (fun _ : Unit => X) (fun _ => Y) Z (fun _ => s))
    (x : Stand f X A) (y : Stand f Y B) (z : Stand f Z (A+B))
    (a : X.Switch) (b : Y.Switch) (c : Z.Switch)
    (j : a.gain.Feeds b.gain c.gain) :
    Screen.Single (x.screen a) (y.screen b) (z.screen c) (trio a b c s j).ram (o.shape Q) t := by
  intro _ _ _ _ hg hh ht hu hw p q r hp hq hr h
  exact (span (fun _ => hs) hf (fun _ => x) (fun _ => y) z (fun _ => a) (fun _ => b) c
    (fun _ => j) (fun _ => ⟨p,hp⟩) (fun _ => ⟨q,hq⟩) ⟨r,hr⟩ (fun _ => h)
    hg hh ht hu hw).single ()

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
