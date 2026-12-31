module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockSecant
public import OAI.NumberTheory.Langlands.WireSys.Echo
import OAI.NumberTheory.Langlands.WireSys.Fan.ULEcho

/-! Two-axis laws for eventual-exact realization. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] (L : T.Lock)
variable {X : B.R.N}

lemma rank_pair_le (x y : L.unary.pred X) (z) :
    rk (L.axis true x ⊓ L.axis false y) ≤ rk (L.shift z x ⊓ y) := by
  have h := (L.product.law.glb ({true,false} : Finset Bool) (fun b => if b then x else y)).1
    (Set.mem_range_self (fun b => if b then z else 1))
  simp at h
  exact h

variable [RankQuotients.{0}] {I : Type} {l : Filter I}

lemma tendsto_rank_pair [T.SecantLaws] {z : I → T.Z}
    (hz : Tendsto (fun i => (z i).1.toAdd) l atTop) (x y : L.unary.pred X) :
    Tendsto (fun i => rk (L.shift (z i) x ⊓ y)) l
      (𝓝 (rk (L.axis true x ⊓ L.axis false y))) := by
  let w (i) (b : Bool) := if b then z i else 1
  have h : T.Escapes w l := by
    rintro (_|_) (_|_) <;> simp [w]
    all_goals exact tendsto_atTop_mono (fun _ => le_abs_self _) hz
  refine (tendsto_iff_ultrafilter ..).mpr fun g hg => ?_
  let U : UFrame I := ⟨g⟩
  obtain ⟨S,⟨Q⟩⟩ := (bdd_const U L.unary).exists_ul
  have hu : T.Escapes w U.f := fun b c hn => (h b c hn).mono_left hg
  obtain ⟨e,he,_⟩ := L.secant hu Q
  rw [← e.rk_app, e.app_inf, he, he, ← Q.cls_inf]
  simpa [w, shift] using Q.tendsto_rk (fun i => L.shift (z i) x ⊓ y)

variable {D : WireSys B.R.N} [D.Attained]

lemma echo_pair [CountableInterFilter l] (g : Bool → I → L.unary.Emb D)
    (h : ∀ {X} (x y : L.unary.pred X),
      Tendsto (fun i => rk (g true i x ⊓ g false i y)) l
        (𝓝 (rk (L.axis true x ⊓ L.axis false y)))) :
    ∃ e : (L.prod Bool).Echo D l, ∀ b {X} (x : L.unary.pred X),
      ∀ᶠ i in l, e.rep (L.axis b x) i = g b i x := by
  have step (u : {U : UFrame I // U.f ≤ l}) :
      ∃ S, ∃ Q : UL u.val (fun _ => D) S,
      ∃ e : (L.prod Bool).Emb S, ∀ b {X} (x : L.unary.pred X),
        Q.cls (fun i => g b i x) = e (L.axis b x) := by
    obtain ⟨S,⟨Q⟩⟩ := (bdd_const u.val D).exists_ul
    let k b := Q.lift (g b)
    have heq {X} (x y : L.unary.pred X) :
        rk (k true x ⊓ k false y) = rk (L.axis true x ⊓ L.axis false y) := by
      simpa [k] using tendsto_nhds_unique (Q.tendsto_rk _) ((h x y).mono_left u.prop)
    have hk : L.unaryAct.ProductLaw k := by
      refine RightAct.ProductLaw.of_univ (k true).common ?_
      intro X p
      rw [show Finset.univ = ({true,false} : Finset Bool) from rfl]
      rw [Finset.inf_insert, Finset.inf_singleton, heq]
      have hw := L.product.law.glb ({true,false} : Finset Bool) p
      rw [Finset.inf_insert, Finset.inf_singleton] at hw
      exact hw
    let := Q.attained
    obtain ⟨e,he,_⟩ := L.product.extend hk
    exact ⟨_,Q,e,fun b _ x => (he b x).symm⟩

  choose S Q e he using step
  let f : (L.prod Bool).Fan D l := ⟨S,Q,e⟩
  have ax b {X} (x : L.unary.pred X) : f.Has (L.axis b x) (fun i => g b i x) :=
    fun u => he u b x
  have hdom : f.domain = ⊤ := by
    refine top_unique ?_
    rw [← L.generated Bool]
    refine Sub.attain_le (iSup_le ?_) f.attainClosed_domain
    rintro b _ _ ⟨x,rfl⟩
    exact ⟨_,ax b x⟩
  obtain ⟨e,he⟩ := Fan.exists_echo hdom
  exact ⟨e, fun b _ x => (he _).unique (ax b x)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
