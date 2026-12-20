module

public import OAI.NumberTheory.Transcendence.Geo.Spread.AGp
public import OAI.NumberTheory.Transcendence.Geo.Along.Ops
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist

/-! # Galois descent of commutative group structure -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
local notation "β" => Sp.map (algebraMap k Ω)
local notation "turn(" σ ")" => Sp.map (AlgHom.toRingHom (AlgEquiv.toAlgHom σ))

namespace OAI.NumberTheory.Transcendence.AGp.Galois

open AlgebraicGeometry AlgebraicGeometry.SFT.Cart AlgebraicGeometry.SFT

variable {U Y : SFT (Sp Ω)} {U₀ Y₀ : SFT (Sp k)}
variable (a : SFT.Cart (Sp.map (algebraMap k Ω)) U U₀) (b : SFT.Cart (Sp.map (algebraMap k Ω)) Y Y₀)
variable (σ : Ω ≃ₐ[k] Ω)

lemma turn_comp : turn(σ) ≫ β = β := by
  rw [← Sp.map_comp]; exact congrArg Sp.map (RingHom.ext fun x => σ.commutes x)

def gTurn : SFT.Cart turn(σ) U U :=
  a.act _ (turn_comp σ)

@[reassoc] lemma gTurn_comp : (gTurn a σ).hom ≫ a.hom = a.hom :=
  a.act_hom _ _

lemma gTurn_eq (t : SFT.Cart turn(σ) U U) (e : t.hom ≫ a.hom = a.hom) :
    gTurn a σ = t :=
  SFT.Cart.ext (a.pb.hom_ext (by rw [gTurn_comp,e]) (by simp))

lemma gTurn_prod : gTurn (a.prod b) σ = (gTurn a σ).prod (gTurn b σ) := by
  refine gTurn_eq _ _ _ ((prod_pb _ _).hom_ext ?_ ?_)
  · rw [Category.assoc, prod_fst a b, prod_fst_assoc (gTurn a σ) (gTurn b σ), gTurn_comp]
  · rw [Category.assoc, prod_snd a b, prod_snd_assoc (gTurn a σ) (gTurn b σ), gTurn_comp]

lemma gTurn_base : gTurn (base β) σ = base turn(σ) :=
  gTurn_eq _ _ _ (turn_comp σ)

lemma desc_gTurn [CharZero k] [IsAlgClosed Ω] (f : U ⟶ Y)
    (h : ∀ σ, (gTurn a σ).Comm (gTurn b σ) f f) :
    ∃ g, a.Comm b f g :=
  a.exists_comm_galois b f fun σ =>
    ⟨_,gTurn_comp a σ,(gTurn a σ).over,by
      rw [←Category.assoc,←(h σ).eq, Category.assoc,gTurn_comp]⟩

end OAI.NumberTheory.Transcendence.AGp.Galois

namespace AlgebraicGeometry.SFT.Cart

export OAI.NumberTheory.Transcendence.AGp.Galois
  (turn_comp gTurn gTurn_comp gTurn_comp_assoc gTurn_eq gTurn_prod gTurn_base desc_gTurn)

end AlgebraicGeometry.SFT.Cart

namespace OAI.NumberTheory.Transcendence.AGp

section
variable {S T : Scheme.{0}} {G : AGp S} {H : AGp T} {u : S ⟶ T} (a : Cart u G H)

private lemma via_pt {U : SFT S} {V : SFT T} (b : SFT.Cart u U V)
    (f : U ⟶ G.alg) (g : V ⟶ H.alg)
    (h : ∀ {R : Type} [CommRing R] {s : S.pt R} (x : U.pt s),
      a.pt rfl (G.run f x) = H.run g (b.pt x)) :
    b.Comm a.alg f g := by
  apply Scheme.Hom.ext_pt
  intro R _ x
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  exact congrArg pt.val (h ⟨x,rfl⟩)

lemma Cart.comm_zeroHom : (SFT.Cart.base u).Comm a.alg G.zeroHom H.zeroHom :=
  via_pt a _ _ _ (fun _ => by simp)

lemma Cart.comm_negHom : a.alg.Comm a.alg G.negHom H.negHom := by
  refine via_pt a _ _ _ fun {R} _ {s} x => ?_
  obtain ⟨x,rfl⟩ := (G.rawEquiv s).surjective x
  simp [← Cart.pt_raw]

end

variable {G : AGp (Sp Ω)} {Y : SFT (Sp k)}

lemma laws_desc_field (a : SFT.Cart β G.alg Y)
    {e m n}
    (he : (SFT.Cart.base β).Comm a G.zeroHom e)
    (hm : (a.prod a).Comm a G.addHom m)
    (hn : a.Comm a G.negHom n) : Laws e m n := by
  have z := a.comm_toBase.comp he
  have p := a.comm_fst a
  have q := a.comm_snd a
  have r := (a.prod a).comm_fst a
  have s := (a.prod a).comm_snd a
  constructor
  · exact ((z.pair a.comm_id).comp hm).unique_field (by rw [(laws G).unit]; exact a.comm_id)
  · exact ((hn.pair a.comm_id).comp hm).unique_field (by rw [(laws G).neg]; exact z)
  · exact ((p.pair q).comp hm).unique_field (by rw [(laws G).comm]; exact (q.pair p).comp hm)
  · refine (((r.comp hm).pair s).comp hm).unique_field ?_
    rw [(laws G).assoc]
    exact ((r.comp p).pair (((r.comp q).pair s).comp hm)).comp hm

/-- Given descent at the level of schemes and Galois compatibility of
the group law, obtain descent as algebraic groups. -/
lemma desc_group [CharZero k] [IsAlgClosed Ω] (a : SFT.Cart β G.alg Y)
    (h : ∀ σ, CartAdditive G G (a.gTurn σ)) :
    ∃ (e : SFT.base _ ⟶ Y) (m : Y.prod Y ⟶ Y) (n : Y ⟶ Y)
      (L : Laws e m n), CartAdditive G L.obj a := by
  let b (σ : Ω ≃ₐ[k] Ω) : Cart turn(σ) G G := ⟨_, h σ⟩
  obtain ⟨e,he⟩ := (SFT.Cart.base β).desc_gTurn a G.zeroHom fun σ => by
    rw [SFT.Cart.gTurn_base]
    exact (b σ).comm_zeroHom
  obtain ⟨m,hm⟩ := (a.prod a).desc_gTurn a G.addHom fun σ => by
    rw [SFT.Cart.gTurn_prod]
    exact (b σ).comm_addHom
  obtain ⟨n,hn⟩ := a.desc_gTurn a G.negHom fun σ => (b σ).comm_negHom
  let L := laws_desc_field a he hm hn
  refine ⟨_,_,_,L, ?_⟩
  intro R _ s t eq x y
  subst t
  change a.pt (G.rawEquiv s (x+y)) = m.pt (SFT.pairPt (a.pt (G.rawEquiv s x)) (a.pt (G.rawEquiv s y)))
  simpa [SFT.Cart.prod_pt] using hm.pt (SFT.pairPt (G.rawEquiv s x) (G.rawEquiv s y))

end OAI.NumberTheory.Transcendence.AGp
