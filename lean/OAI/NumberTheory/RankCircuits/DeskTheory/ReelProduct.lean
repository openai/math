module

public import OAI.NumberTheory.RankCircuits.DeskTheory.ReelIso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

def unit (C : Costs S K) : Reel C Unit Unit :=
  ⟨fun _ => 0,id⟩

@[simp] lemma unit_shot (s) : (unit C).shot s = 0 := rfl
@[simp] lemma unit_port : (unit C).port = id := rfl

lemma stock_unit : (unit C).Stock where
  light := Light.const _
  valid _ := valid_zero
  capture _ := by
    have h : (0 : Shot C Unit).bill .cold = 0 := by
      simpa using Shot.scale_bill (x := (0 : Shot C Unit)) valid_zero le_rfl
    simp [h]
  onto := Function.surjective_id
  ported := fun _ _ _ _ _ => Subsingleton.elim ..
  joined := ⟨rfl,rfl,fun _ _ => Shot.Adv.zero⟩
  hom := fun _ _ _ _ => (map_zero _).symm

def prod (x : Reel C Ω α) (y : Reel C Ω' β) : Reel C (Ω × Ω') (α × β) where
  shot s := (x.shot s).prod (y.shot s)
  port := Prod.map x.port y.port

variable {x x' x'' : Reel C Ω α} {y y' y'' : Reel C Ω' β}

@[simp] lemma prod_shot {s} : (x.prod y).shot s = (x.shot s).prod (y.shot s) := rfl
@[simp] lemma prod_port : (x.prod y).port = Prod.map x.port y.port := rfl

lemma prod_trial (T : Config S K α) (U : Config S K β) (s : Clock) :
    (x.prod y).trial (T.prod U) s = (x.trial T s).prod (y.trial U s) := by
  ext1
  · simp only [trial_cfg, prod_shot, Shot.cfg_prod, prod_port, Config.prod,
      map_add,pull_pull]
    abel
  · rfl

lemma prod_comm_iso (x : Reel C Ω α) (y : Reel C Ω' β) :
    (x.prod y).Iso (y.prod x) (Equiv.prodComm ..) (Equiv.prodComm ..) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot,Shot.prod,map_add,Shot.pull_pull]
  exact add_comm ..

lemma prod_assoc_iso {Ω'' γ : Type} (x : Reel C Ω α) (y : Reel C Ω' β) (z : Reel C Ω'' γ) :
    ((x.prod y).prod z).Iso (x.prod (y.prod z)) (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot, Shot.prod, map_add, Shot.pull_pull]
  exact add_assoc ..

lemma prod_unit_iso (x : Reel C Ω α) :
    (x.prod (unit C)).Iso x (Equiv.prodPUnit _) (Equiv.prodPUnit _) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot, unit_shot, Shot.prod, map_zero, add_zero]; rfl

lemma Iso.prod {A B α' β' : Type} {u : Reel C A α'} {v : Reel C B β'}
    {e E d D} (h : x.Iso u e E) (k : y.Iso v d D) :
    (x.prod y).Iso (u.prod v) (e.prodCongr d) (E.prodCongr D) := by
  constructor
  · intro s
    simp only [prod_shot,h.shot,k.shot,Shot.prod,map_add,Shot.pull_pull]
    rfl
  · funext ⟨i,j⟩; exact Prod.ext (h.comm i) (k.comm j)

omit [NumberField K] in
lemma prod_holds {X : Config S K Ω} {Y : Config S K Ω'} {p : S.Site}
    {f : Ω → α} {g : Ω' → β} (h : X.Holds p f) (k : Y.Holds p g) :
    (X.prod Y).Holds p (Prod.map f g) :=
  fun _ _ a => Prod.ext ((h.pull Prod.fst).add a) ((k.pull Prod.snd).add_left a)

lemma Ported.prod (hx : Ported x) (hy : Ported y) : Ported (x.prod y) :=
  fun _ hs => prod_holds (hx hs) (hy hs)

lemma Joined.prod (hx : Joined x x' x'') (hy : Joined y y' y'') :
    Joined (x.prod y) (x'.prod y') (x''.prod y'') :=
  ⟨congrArg₂ Prod.map hx.left hy.left,congrArg₂ Prod.map hx.right hy.right,
    fun hs ht => (hx.adv hs ht).prod (hy.adv hs ht)⟩

lemma Scaled.prod {r : ℝ} (hx : Scaled x x' r) (hy : Scaled y y' r) :
    Scaled (x.prod y) (x'.prod y') r :=
  ⟨congrArg₂ Prod.map hx.port hy.port,fun hs => by
    rw [prod_shot,prod_shot,hx.eq hs,hy.eq hs,Shot.scale_prod]⟩

lemma Hom.prod (hx : x.Hom) (hy : y.Hom) : (x.prod y).Hom :=
  fun _ hr _ hs => ((hx.scaled hr).prod (hy.scaled hr)).eq hs

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Pulse.prod (hx : x.Pulse) (hy : y.Pulse) : (x.prod y).Pulse where
  light := hx.light.combine hy.light Shot.prod
  valid hs := (hx.valid hs).prod (hy.valid hs)
  capture a := by
    have h := (hx.capture a).add (hy.capture a)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge a] with s hs
    exact (Shot.prod_bill _ (hx.valid (sub_nonneg.mpr hs)) (hy.valid (sub_nonneg.mpr hs))).symm

lemma Reaches.prod (hx : x.Reaches x') (hy : y.Reaches y') :
    (x.prod y).Reaches (x'.prod y') := by
  obtain ⟨_,a,b,c⟩ := hx
  obtain ⟨_,u,v,w⟩ := hy
  exact ⟨_,a.prod u,b.prod v,c.prod w⟩

lemma Roll.prod (hx : x.Roll) (hy : y.Roll) : (x.prod y).Roll :=
  ⟨hx.toPulse.prod hy.toPulse,hx.reaches.prod hy.reaches⟩

lemma Stock.prod (hx : x.Stock) (hy : y.Stock) : (x.prod y).Stock :=
  ⟨hx.toPulse.prod hy.toPulse,hx.onto.prodMap hy.onto,hx.ported.prod hy.ported,
    hx.joined.prod hy.joined,hx.hom.prod hy.hom⟩

lemma Quote.prod {u : Shot C Ω} {v : Shot C Ω'}
    (hx : x.Quote u) (hy : y.Quote v) : (x.prod y).Quote (u.prod v) := by
  refine ⟨hx.valid.prod hy.valid, fun a => ?_⟩
  obtain ⟨d,l,e⟩ := hx.complete_to a
  obtain ⟨d',l',e'⟩ := hy.complete_to a
  refine ⟨fun t => (d t).prod (d' t), ?_, ?_⟩
  · have h := l.add l'
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [e,e'] with t i j
    exact (Shot.prod_bill _ i.1 j.1).symm
  · filter_upwards [e,e'] with t ⟨i,h,k⟩ ⟨j,h',k'⟩
    exact ⟨i.prod j,prod_holds h h',k.prod k'⟩

lemma Roll.price_prod (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : Config S K α} {U : Config S K β} (hT : T.Good) (hU : U.Good) :
    (x.prod y).price v (T.prod U) = x.price v T + y.price v U := by
  have hp : (T.prod U).Good := by simp [Config.prod,hT,hU]
  apply tendsto_nhds_unique ((hx.prod hy).tendsto v hp)
  refine ((hx.tendsto v hT).add (hy.tendsto v hU)).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [prod_trial,Shot.prod_bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs)]

lemma Roll.base_prod (hx : x.Roll) (hy : y.Roll) (v : Flavor K) :
    (x.prod y).price v 0 = x.price v 0 + y.price v 0 := by
  simpa [Config.prod] using hx.price_prod hy v good_zero good_zero

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
