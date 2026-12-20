/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.CapMesh
public import OAI.NumberTheory.RankCircuits.Flags.ShowOps

/-!
# Pairing and boundedness on points
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj

variable (V : C.Chart g)
variable {X Y Z T : V.carrier.Flag} {hx : X.Fits g} {hy : Y.Fits g}
  {hz : Z.Fits g} {ht : T.Fits g}

def weight := V.read V.carrier.dim

theorem weight_eq : V.weight = V.read V.carrier.dim := Eq.refl _

theorem legalPoint_weight : Legal (@weight G g κ C) := by
  change Legal (fun v : C.Chart g => v.read' _ v.small_dim)
  legal

def pairing (p q : V.Point) := V.read ((V.rep p).pair (V.rep q))

private theorem pairing_left (hz : Z.Fits g) (e : V.showFlag X hx = V.showFlag Y hy) :
    V.read (X.pair Z) = V.read (Y.pair Z) := by
  rw [V.read_eq (V.small_pair hx hz) (V.small_pair hy hz)]
  obtain ⟨_,_,m,h⟩ := hz.bound
  rtrop only [V.show_eq.mp e,h.pair_lip X Y (V.up m),V.le,m]

theorem pairing_show : V.pairing (V.showFlag X hx) (V.showFlag Y hy) = V.read (X.pair Y) := by
  rw [pairing, V.pairing_left (V.repFits _) (V.show_rep _),
    Flag.pair_comm,V.pairing_left hx (V.show_rep _),Flag.pair_comm]

theorem legalPoint_pairing : Legal (@pairing G g κ C) := by
  legal_intro I v hv p hp q hq
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [pairing_show]
  change Plot (fun i => (v i).read' _ ((v i).small_pair (m i) (m' i)))
  legal

variable (p q r s : V.Point)

theorem pairing_superadd : V.pairing p r + V.pairing q r ≤ V.pairing (p+q) r := by
  obtain ⟨x,m,rfl⟩ := V.show_surj p
  obtain ⟨y,n,rfl⟩ := V.show_surj q
  obtain ⟨z,k,rfl⟩ := V.show_surj r
  simp only [← show_add,pairing_show]
  have a := V.small_pair m k
  have b := V.small_pair n k
  rw [← V.read_add a b]
  exact V.read_mono (by rtrop) (V.small_pair (m.add n) k) (Flag.pair_superadd ..)

theorem pairing_sort :
    V.pairing p q + V.pairing r s ≤
      V.pairing (p ⊓ r) (q ⊓ s) + V.pairing (p ⊔ r) (q ⊔ s) := by
  obtain ⟨x,m,rfl⟩ := V.show_surj p
  obtain ⟨y,n,rfl⟩ := V.show_surj q
  obtain ⟨z,k,rfl⟩ := V.show_surj r
  obtain ⟨t,f,rfl⟩ := V.show_surj s
  simp only [← show_inf,← show_sup,pairing_show]
  have a := V.small_pair m n
  have b := V.small_pair k f
  have c := V.small_pair (m.inf k) (n.inf f)
  have d := V.small_pair (m.sup k) (n.sup f)
  rw [← V.read_add a b,← V.read_add c d]
  exact V.read_mono (by rtrop) (by rtrop) (Flag.pair_sort ..)

theorem show_box {a} (x : X.box a) (m : g.Mod a) :
    V.constant (-g.res a) ≤ V.showFlag X hx ∧ V.showFlag X hx ≤ V.constant (g.res a) := by
  rw [← Scale.res_neg,← V.show_const m.neg (ma := V.up m.neg),
    ← V.show_const m (ma := V.up m)]
  obtain ⟨h,k⟩ := (Flag.within_iff _ _ _ (V.up m.neg) (V.up m)).mp x
  exact ⟨V.show_mono h,V.show_mono k⟩

private def price (X : V.carrier.Flag) (t : MeshIndex) : G.R :=
  G.res' _ (G.capMesh_mod t) + G.res G.v * V.rel (X.d₁ (X.clip _ (G.capMesh_mod t)))

private theorem cheap_cap {t} (e : g < G) (h : ∀ s, V.price X t ≤ V.price X s)
    (hx : X.Fits g) :
    g.Mod (G.capMesh t) ∧ V.Tiny (X.d₁ (X.clip _ (G.capMesh_mod t))) := by
  obtain ⟨b,n,m,w⟩ := hx.bound
  obtain ⟨j,p⟩ := G.capMesh_res_surject (x := G.res (b+1)) (by rtrop) (by rtrop)
  have q : G.capMesh j =ₐ[G.v] b+1 := by rtrop [G.capMesh_mod j]
  have w' : X.box (G.capMesh j) := w.mono (by trop)
  specialize h j; unfold price at h
  rw [w'.clip,Flag.d₁_self] at h
  rtrop [G.capMesh_nonneg t,G.capMesh_mod t,X.d₁_nonneg (X.clip _ (G.capMesh_mod t)),
    G.capMesh_mod j]

/-- Uniform boundedness in the coarsened score sense follows
even though for representatives we only require pointwise
`Fits`. At separated scales, use a soft optimization in the fine
residue charging the clip radius plus an enormous penalty for
changing the flag by appreciable normalized d₁. -/
theorem boundedPoint {I : Probe} {v : I → C.Chart g} {p : ∀ i, (v i).Point}
    (l : Legal v) (k : Legal p) :
    ∃ a, 0 ≤ a ∧ ∀ i, (v i).constant (-a) ≤ p i ∧ p i ≤ (v i).constant a := by
  obtain ⟨x,lx,m,rfl⟩ := exists_showFlag k
  rcases lt_or_ge g G with e | e
  · have lp : Legal (fun i => (v i).price (x i)) := by unfold price; legal
    obtain ⟨f,lf,h⟩ := lp.choose_min (by legal)
    have cheap i := (v i).cheap_cap e (h i) (m i)
    obtain ⟨a,b,n,w⟩ := (show Legal (fun i => G.capMesh (f i)) by legal).exists_mod_bound
      (fun i => (cheap i).1)
    refine ⟨g.res a,by rtrop,fun i => ?_⟩
    have r : ((x i).clip _ (G.capMesh_mod (f i))).box a :=
      (Flag.clip_box (G.capMesh_nonneg (f i))).mono ((le_abs_self _).trans (w i))
    dsimp only
    rw [((v i).show_eq (hy := r.fits b)).mpr (cheap i).2]
    exact (v i).show_box r b
  · obtain ⟨a,d,n,r⟩ := Flag.boxes lx
    have b : g.Mod a := by trop
    exact ⟨g.res a,by rtrop,fun i => (v i).show_box (r i) b⟩

end OAI.NumberTheory.RankCircuits.HX.Chart
