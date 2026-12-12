module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Galois
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-!
# Acting on base changes and descent of homomorphisms
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Cart

section
variable {S T : Scheme.{0}} {G H : AGp S} {G' H' : AGp T} {u : S ⟶ T}
    (a : Cart u G G') (b : Cart u H H')

lemma comm_addHom : (a.alg.prod a.alg).Comm a.alg G.addHom G'.addHom := by
  apply Scheme.Hom.ext_pt
  intro R _ x
  let s := (G.alg.prod G.alg).π.pt x
  let z : (G.alg.prod G.alg).pt s := ⟨x,rfl⟩
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  suffices a.alg.pt (G.addHom.pt z) = G'.addHom.pt ((a.alg.prod a.alg).pt z) from
    congrArg Subtype.val this
  obtain ⟨p,hp⟩ := (G.rawEquiv s).surjective ((SFT.fst _ _).pt z)
  obtain ⟨q,hq⟩ := (G.rawEquiv s).surjective ((SFT.snd _ _).pt z)
  rw [← SFT.pairPt_fst_snd z, ← hp, ← hq]
  simp [← pt_raw]

variable (σ : S ⟶ S) (e : σ ≫ u = u)

/-- Any endomorphism over the base acts on a base change. -/
def twist : Cart σ G G :=
  (a.exists_factor a e).choose

@[simp] lemma twist_comp : ((a.twist σ e).comp a).cast e = a :=
  (a.exists_factor a e).choose_spec

@[reassoc (attr := simp)] lemma twist_alg_hom :
    (a.twist σ e).alg.hom ≫ a.alg.hom = a.alg.hom :=
  congrArg (fun c => c.alg.hom) (a.twist_comp σ e)

variable {a b}
lemma Comm.twist {f : G ⟶ H} {g : G' ⟶ H'} (h : a.Comm b f g) :
    (a.twist σ e).Comm (b.twist σ e) f f := by
  rw [← comm_comp_iff _ _ h, ← comm_cast_iff _ _ e, twist_comp, twist_comp]
  exact h

end

variable {k K : Type} [Field k] [Field K]
    {G H : AGp (Sp K)} {G' H' : AGp (Sp k)} {u : Sp K ⟶ Sp k}
    (a : Cart u G G') (b : Cart u H H')
    (σ : Sp K ⟶ Sp K) (e : σ ≫ u = u)

@[simp] lemma twist_liftRat (x : G'.ratPt) :
    (a.twist σ e).liftRat (a.liftRat x) = a.liftRat x := by
  rw [← comp_liftRat, ← cast_liftRat _ e, twist_comp]

@[simp] lemma twist_liftLie (x : G'.ratLie) :
    (a.twist σ e).liftLie (a.liftLie x) = a.liftLie x := by
  rw [← comp_liftLie, ← cast_liftLie _ e, twist_comp]

lemma liftMap_injective_field : Function.Injective (a.liftMap b) := by
  intro f g h
  exact alg_injective ((a.comm_liftMap b f).alg.unique_field (h.symm ▸ (a.comm_liftMap b g).alg))

lemma desc_isAdditive {f : G ⟶ H} {g : G'.alg ⟶ H'.alg}
    (h : a.alg.Comm b.alg f.alg g) : IsAdditive G' H' g :=
  (isAdditive_iff ..).mpr ((a.comm_addHom.comp h).unique_field (by
    rw [comm_alg_addHom]
    exact (h.prodMap h).comp b.comm_addHom))

lemma exists_comm_galois [CharZero k] [IsAlgClosed K] (f : G ⟶ H)
    (h : ∀ σ e, (a.twist σ e).Comm (b.twist σ e) f f) :
    ∃ g : G' ⟶ H', a.Comm b f g := by
  obtain ⟨φ,rfl⟩ : ∃ φ, Sp.map φ = u :=
    ⟨_, congrArg Scheme.pt.hom (Sp.pt_toRingHom ⟨u⟩)⟩
  let := φ.toAlgebra
  obtain ⟨g,hg⟩ := SFT.Cart.exists_comm_galois a.alg b.alg f.alg fun σ => by
    have eq : Sp.map σ.toAlgHom.toRingHom ≫ Sp.map φ = Sp.map φ := by
      rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext fun x => σ.commutes x)
    refine ⟨_, a.twist_alg_hom _ eq, (a.twist _ eq).alg.pb.w, ?_⟩
    rw [← Category.assoc, ← (h _ eq).alg.eq, Category.assoc, twist_alg_hom]
  exact ⟨ofAlg _ _ g (a.desc_isAdditive b hg), by erw [Comm, ofAlg_alg]; exact hg⟩

lemma exists_liftMap_eq_galois [CharZero k] [IsAlgClosed K] (f : G ⟶ H)
    (h : ∀ σ e, (a.twist σ e).liftMap (b.twist σ e) f = f) :
    ∃ g, a.liftMap b g = f := by
  simpa only [comm_iff_liftMap] using a.exists_comm_galois b f
    (fun σ e => (comm_iff_liftMap ..).mpr (h σ e))

end OAI.NumberTheory.Transcendence.AGp.Cart
