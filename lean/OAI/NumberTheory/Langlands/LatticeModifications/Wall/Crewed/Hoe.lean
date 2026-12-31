module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Rake
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.Ideal

/-!
# Principalizing on a noble lift
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG Space Job

variable {G : Ground}

section
variable {k : Type} [Field k] [ChartedAPI k] {X Y : Space k}

lemma iso_blowup {I : QIdeal X} {f : Y ⟶ X} (b : IsBlowup I f) :
    IsoAbove f I.good := by
  have sq := (X.onSet I.good).isPullback_preimage f
  have h : Charted (X.onSet I.good).space :=
    b.target.openImm (openImm_onSet I.isOpen_good)
  exact IsoAbove.iff_isIso.mpr (b.base_good sq h
    (b.domain.pullback h b.target sq)
    (range_ptMap_onSet _).le)

end

section
variable {k : Type} [CommRing k] {X : Space k}

def stillLine (L : QC.Line X) : ELine (GD.discrete X) where
  sheaf := {
    val := L.sheaf
    act := fun {A x y _} h => (show x = y from h.src.symm.trans h.tgt) ▸ LinearMap.id
    act_bij := by
      rintro _ _ _ _ ⟨rfl,rfl⟩
      exact Function.bijective_id
    act_act := by
      rintro _ _ _ _ _ _ _ ⟨rfl,rfl⟩ h
      cases h.src.symm.trans h.tgt
      intros; rfl
    map_act := by
      rintro _ _ _ _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      intros; rfl }
  isLine := L.isLine

lemma stand (D : QIdeal.Stamp X) (t : Parameter (GD.discrete X))
    (v : t.sec.zeroSetᶜ ⊆ D.ideal.good) :
    ∃ L : VLine t, L.line.val = D.L := by
  have ex {A} (x : X A) (hx : IsUnit (t.val x)) :
      ∃ b : D.L.Frame x, (D.e.app x b.vec : A) = 1 := by
    have e : D.ideal.val x = ⊤ := by
      rw [D.ideal.val_eq_top]; intro p; apply v
      rw [Set.mem_compl_iff,t.point_zeroSet]
      exact fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hx)
    have u : 1 ∈ D.ideal.val x := by rw [e]; trivial
    obtain ⟨m,hm⟩ := u
    have h : D.L.IsFrame m := .of_pair (D.e.appL x) hm
    exact ⟨h.frame, by simpa⟩
  choose b hb using @ex
  refine ⟨⟨stillLine D.L, (fun x hx => b x hx), ?_, ?_⟩,rfl⟩
  · intro A B x y φ e hx hy
    let m := D.L.sheaf.map φ e (b x hx).vec
    have u : (D.e.app y m : B) = 1 := by
      rw [D.e.naturality,hb]
      exact map_one φ.hom
    let d : D.L.sheaf.obj y →ₗ[B] B := D.e.appL y
    have m' : d m = 1 := u
    have p : d (b y hy).vec = 1 := hb y hy
    have h := congrArg d ((b y hy).coeff_smul_vec m)
    rw [map_smul,p,m',smul_eq_mul,mul_one] at h
    change m = (b y hy).vec
    exact ((b y hy).coeff_smul_vec m).symm.trans (by rw [h,one_smul])
  · rintro _ _ _ _ ⟨rfl,rfl⟩ _ _; rfl

end

lemma proveRakeAPI [ChartedAPI G.k] [BlowupAPI] [AmpleAPI]
    (l : Wash G) : RakeAPI G where
  one {X} x {I} i := by
    obtain ⟨W,f,b⟩ := x.charted.exists_blowup i.fg
    let Z : X.Lift := ⟨W,f⟩
    obtain ⟨D,hD,-⟩ := b.exists_stamp
    have a := b.ample D hD
    have z : Z.Modest := by
      obtain ⟨L,hL⟩ := stand D Z.job.param (hD.symm ▸ (i.pull Z).good)
      exact ⟨b.domain,b.proper,(iso_blowup b).mono i.good,L,hL.symm ▸ a⟩
    obtain ⟨Y,g,y,hg⟩ := l X x Z z
    have e : g ≫ f = Y.map := y.over
    refine ⟨Y,⟨y.noble,?_,?_⟩, D.pull g, ?_, ?_⟩
    · rintro _ rfl
      rw [← e,QIdeal.pull_comp]
      exact b.principal.pull _
    · intro U u v h hp
      obtain ⟨k,hk⟩ := (b.universal v u.charted.blowTest (hp I rfl)
        (u.dense.mono (by
          rw [QIdeal.good_pull]
          exact fun _ hx => i.good (Job.away_nz h hx)))).exists
      have ak : U.param.Away Z.job.param k := by
        subst v; exact h
      obtain ⟨s,rfl⟩ := y.lift u ak
      exact ⟨s,by rw [← hk,Category.assoc,e]⟩
    · rw [← e,QIdeal.pull_comp,← hD]; rfl
    · rw [← e]
      exact a.pull hg.affine.quasiAffine

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
