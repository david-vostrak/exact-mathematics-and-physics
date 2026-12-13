-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  LargeSRGs.lean
  100% Axiom-Free (`0` axioms) Lean 4 formalizations of:
    1. Hoffman-Singleton_50: srg(50,7,0,1), alpha = 15 (both via Universal SRG AND Girth-5 Moore Theorem + witness + s=3 regularity)
    2. Gewirtz_56: srg(56,10,0,2), alpha = 16 (Hoffman tight + witness + s=4 regularity)
    3. M22_77: srg(77,16,0,4), alpha = 21 (Hoffman tight + witness + s=6 regularity)
    4. Higman-Sims_100: srg(100,22,0,6):
       - Hoffman bound: 30*|S| <= 800 -> |S| <= 26
       - Exact Vertex-Transitive Non-Neighborhood M22 Lifting (`<g1, g2>` transitive on all 100 vertices):
         |S| <= 1 + alpha(M22_77) = 1 + 21 = 22!
       - Explicit 22-vertex witness `{1..22}` -> `alpha(Higman-Sims_100) = 22` EXACTLY!
-/

import HoffmanDelsarte.BitmaskBridge

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace HoffmanDelsarte

/-! ### 1. Hoffman-Singleton Graph `srg(50, 7, 0, 1)` (`alpha = 15`) -/

def hs50Mask (i : Nat) : Nat :=
  if i < 50 then
    (if i < 25 then
    (if i < 12 then
      (if i < 6 then
        (if i < 3 then
          (if i < 1 then 36319350751250 else (if i < 2 then 72638701502469 else 145277403004938))
        else
          (if i < 4 then 290554806009876 else (if i < 5 then 581109612019721 else 571885666435648)))
      else
        (if i < 9 then
          (if i < 7 then 53055798116512 else (if i < 8 then 72026735771968 else 142988319654528))
        else
          (if i < 10 then 285943353311520 else (if i < 11 then 284228084320256 else 567391016719360))))
    else
      (if i < 18 then
        (if i < 15 then
          (if i < 13 then 44066498684928 else (if i < 14 then 88099711373312 else 142114562253824))
        else
          (if i < 16 then 158407017955328 else (if i < 17 then 282729174433792 else 565425062871040)))
      else
        (if i < 21 then
          (if i < 19 then 40134590988288 else (if i < 20 then 79204029071360 else 75058900893696))
        else
          (if i < 23 then (if i < 22 then 150084483284992 else 299103814680576) else (if i < 24 then 564122768900096 else 37529970540544)))))
  else
    (if i < 37 then
      (if i < 31 then
        (if i < 28 then
          (if i < 26 then 403735585 else (if i < 27 then 807471170 else 574754948))
        else
          (if i < 29 then 109322504 else (if i < 30 then 218645008 else 12887138817)))
      else
        (if i < 34 then
          (if i < 32 then 25774276642 else (if i < 33 then 18262524996 else 3238037640))
        else
          (if i < 35 then 6443569424 else (if i < 36 then 412321581313 else 824642146818))))
    else
      (if i < 43 then
        (if i < 40 then
          (if i < 38 then 584132403236 else (if i < 39 then 103080411208 else 206160790672))
        else
          (if i < 41 then 13194148003969 else (if i < 42 then 26388295976194 else 18691698985476)))
      else
        (if i < 46 then
          (if i < 44 then 3298537508904 else (if i < 45 then 6597074002000 else 422212482109505))
        else
          (if i < 48 then (if i < 47 then 844424931713154 else 598134327656708) else (if i < 49 then 105553120527880 else 211106241054768))))))
  else 0

def hs50Adj : Nat → Nat → Int := adjOfMask hs50Mask
def hs50WitMask : Nat := 283966605404325

theorem hs50_isSRG : IsSRG 50 7 0 1 hs50Adj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 50 7 0 1 hs50Mask = true)

/-- Proof directly from the Universal Girth-5 Moore Graph Theorem (`m = 2, s = 3 -> 3*(4+1) = 15`)! -/
theorem hs50_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 50 hs50Adj x) :
    cardNat 50 x ≤ 15 :=
  hoffman_moore_girth5_universal 2 hs50_isSRG hind

theorem hs50_witness :
    IsIndepIndicator 50 hs50Adj (fun i => bitAt hs50WitMask i) ∧
    cardNat 50 (fun i => bitAt hs50WitMask i) = 15 :=
  indepWitness_of_check (rfl : checkIndepWitness 50 15 hs50Mask hs50WitMask = true)

theorem hs50_tightness_regularity {x : Nat → Int} (hind : IsIndepIndicator 50 hs50Adj x)
    (hcard : cardNat 50 x = 15) {i : Nat} (hi : i < 50) (hout : x i = 0) :
    sumN 50 (fun j => hs50Adj i j * x j) = 3 :=
  hoffman_srg_tightness_outside (r := 2) (s := 3) hs50_isSRG
    (Nat.succ_pos 49) (Nat.succ_pos 4) rfl rfl rfl hind (congrArg (10 * ·) hcard) hi hout

/-! ### 2. Gewirtz Graph `srg(56, 10, 0, 2)` (`alpha = 16`) -/

def gewirtzMask (i : Nat) : Nat :=
  if i < 56 then
    (if i < 28 then
    (if i < 14 then
      (if i < 7 then
        (if i < 3 then
          (if i < 1 then 46443444239466560 else (if i < 2 then 23925931400822912 else 8022382597935104))
        else
          (if i < 5 then (if i < 4 then 19720983497965568 else 36468645316001792) else (if i < 6 then 12103991211331584 else 20311037915957249)))
      else
        (if i < 10 then
          (if i < 8 then 38352288560972034 else (if i < 9 then 27725560692088960 else 56312589949485056))
        else
          (if i < 12 then (if i < 11 then 15780362683228160 else 41236102377390144) else (if i < 13 then 54049964497567780 else 37166245027513600))))
    else
      (if i < 21 then
        (if i < 17 then
          (if i < 15 then 10139017634908672 else (if i < 16 then 45142107742011404 else 36631608849073154))
        else
          (if i < 19 then (if i < 18 then 5139805096641025 else 40542567667335208) else (if i < 20 then 18229930706076673 else 9185424291660290)))
      else
        (if i < 24 then
          (if i < 22 then 18299241545894912 else (if i < 23 then 4798324578222848 else 22623624267587632))
        else
          (if i < 26 then (if i < 25 then 27031511622680596 else 9103963257313282) else (if i < 27 then 4557485629247745 else 13517398367797464)))))
  else
    (if i < 42 then
      (if i < 35 then
        (if i < 31 then
          (if i < 29 then 1345802435887648 else (if i < 30 then 3417282175172880 else 2608041666029576))
        else
          (if i < 33 then (if i < 32 then 880708982153732 else 2395835883126793) else (if i < 34 then 2825744951066642 else 1180875509729440)))
      else
        (if i < 38 then
          (if i < 36 then 1760318121317456 else (if i < 37 then 593736290533509 else 466192930329736))
        else
          (if i < 40 then (if i < 39 then 371634930532676 else 163827232710754) else (if i < 41 then 590644265088 else 305080184832))))
    else
      (if i < 49 then
        (if i < 45 then
          (if i < 43 then 620224925696 else (if i < 44 then 215071596608 else 910633731608))
        else
          (if i < 47 then (if i < 46 then 157379821632 else 310622453888) else (if i < 48 then 691759745300 else 415544377395)))
      else
        (if i < 52 then
          (if i < 50 then 113816832296 else (if i < 51 then 52344938511 else 14495516388))
        else
          (if i < 54 then (if i < 53 then 214305798 else 185648417) else (if i < 55 then 27792202 else 375441))))))
  else 0

def gewirtzAdj : Nat → Nat → Int := adjOfMask gewirtzMask
def gewirtzWitMask : Nat := 5633005335446384

theorem gewirtz_isSRG : IsSRG 56 10 0 2 gewirtzAdj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 56 10 0 2 gewirtzMask = true)

theorem gewirtz_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 56 gewirtzAdj x) :
    cardNat 56 x ≤ 16 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 2) (s := 4) gewirtz_isSRG (Nat.succ_pos 55) (Nat.succ_pos 5) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 224 238 = true))

theorem gewirtz_witness :
    IsIndepIndicator 56 gewirtzAdj (fun i => bitAt gewirtzWitMask i) ∧
    cardNat 56 (fun i => bitAt gewirtzWitMask i) = 16 :=
  indepWitness_of_check (rfl : checkIndepWitness 56 16 gewirtzMask gewirtzWitMask = true)

theorem gewirtz_tightness_regularity {x : Nat → Int} (hind : IsIndepIndicator 56 gewirtzAdj x)
    (hcard : cardNat 56 x = 16) {i : Nat} (hi : i < 56) (hout : x i = 0) :
    sumN 56 (fun j => gewirtzAdj i j * x j) = 4 :=
  hoffman_srg_tightness_outside (r := 2) (s := 4) gewirtz_isSRG
    (Nat.succ_pos 55) (Nat.succ_pos 5) rfl rfl rfl hind (congrArg (14 * ·) hcard) hi hout

/-! ### 3. M22 Graph `srg(77, 16, 0, 4)` (`alpha = 21`) -/

def m22Mask (i : Nat) : Nat :=
  if i < 77 then
    (if i < 38 then
    (if i < 19 then
      (if i < 9 then
        (if i < 4 then
          (if i < 2 then (if i < 1 then 50784055390560785072192 else 86368270653096739471872) else (if i < 3 then 44424425757913389209600 else 27228018071781496717568))
        else
          (if i < 6 then
            (if i < 5 then 114600481191868862857344 else 58183377360358618436608)
          else
            (if i < 7 then 95261329685248990248961 else (if i < 8 then 31142770289736822161424 else 113799135839927658381320))))
      else
        (if i < 14 then
          (if i < 11 then
            (if i < 10 then 59630281290018327691266 else 82798376283437837328416)
          else
            (if i < 12 then 96863932509775696240644 else (if i < 13 then 87439018827978278699044 else 48183517030755538045952)))
        else
          (if i < 16 then
            (if i < 15 then 115705508922562398126080 else 17157819492059522269456)
          else
            (if i < 17 then 80690706895895401595393 else (if i < 18 then 113964422884844995870856 else 45158003855399114506306)))))
    else
      (if i < 28 then
        (if i < 23 then
          (if i < 21 then (if i < 20 then 95633848138383759810560 else 15653242465571618048064) else (if i < 22 then 30105460426181762434304 else 81481867643216453444224))
        else
          (if i < 25 then
            (if i < 24 then 85625192606659112075304 else 94752574779276021235717)
          else
            (if i < 26 then 24515889520409334272018 else (if i < 27 then 85300271161330204934668 else 80872336494783132336289))))
      else
        (if i < 33 then
          (if i < 30 then
            (if i < 29 then 47383057775920400631816 else 56765532350390792651778)
          else
            (if i < 31 then 14406982284182052028960 else (if i < 32 then 28454250266167337042180 else 56816766659847454298112)))
        else
          (if i < 35 then
            (if i < 34 then 23797742854145690329105 else 42566440809971535319232)
          else
            (if i < 36 then 42578689442072684923010 else (if i < 37 then 47266395599886532740168 else 28356681088659054068756))))))
  else
    (if i < 57 then
      (if i < 47 then
        (if i < 42 then
          (if i < 40 then (if i < 39 then 23628045692964643680515 else 14172720034402382383984) else (if i < 41 then 1901167561925971952768 else 1697532800843865180672))
        else
          (if i < 44 then
            (if i < 43 then 3692879637419447754752 else 3592791638908489179456)
          else
            (if i < 45 then 2760094082660288823302 else (if i < 46 then 3118364439965542711344 else 1079206586628142813193))))
      else
        (if i < 52 then
          (if i < 49 then
            (if i < 48 then 3030093887052406849826 else 2695098132483352297556)
          else
            (if i < 50 then 1783137222141485062528 else (if i < 51 then 1499446474380608181824 else 893802396471154183195)))
        else
          (if i < 54 then
            (if i < 53 then 236925369196814436385 else 209975829026676421144)
          else
            (if i < 55 then 113923056174007584645 else (if i < 56 then 29327440773436793070 else 55384948884113424)))))
    else
      (if i < 67 then
        (if i < 62 then
          (if i < 59 then
            (if i < 58 then 46023948374770689 else 56341734005018624)
          else
            (if i < 60 then 24524216166539274 else (if i < 61 then 43071418238767872 else 29858784780271712)))
        else
          (if i < 64 then
            (if i < 63 then 17038926083080324 else 41192398122911248)
          else
            (if i < 65 then 46215928525883649 else (if i < 66 then 27383433726756898 else 22679664464048216))))
      else
        (if i < 72 then
          (if i < 69 then
            (if i < 68 then 13622963295225286 else 3749334769541536)
          else
            (if i < 70 then 3062140061786692 else (if i < 71 then 1705342542544959 else 488183163051657)))
        else
          (if i < 74 then
            (if i < 73 then 886010381324 else 759482593411)
          else
            (if i < 75 then 427939072744 else (if i < 76 then 125359776565 else 231431506)))))))
  else 0

def m22Adj : Nat → Nat → Int := adjOfMask m22Mask
def m22WitMask : Nat := 19521879429777485731089

theorem m22_isSRG : IsSRG 77 16 0 4 m22Adj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 77 16 0 4 m22Mask = true)

theorem m22_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 77 m22Adj x) :
    cardNat 77 x ≤ 21 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 2) (s := 6) m22_isSRG (Nat.succ_pos 76) (Nat.succ_pos 7) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 462 484 = true))

theorem m22_witness :
    IsIndepIndicator 77 m22Adj (fun i => bitAt m22WitMask i) ∧
    cardNat 77 (fun i => bitAt m22WitMask i) = 21 :=
  indepWitness_of_check (rfl : checkIndepWitness 77 21 m22Mask m22WitMask = true)

theorem m22_tightness_regularity {x : Nat → Int} (hind : IsIndepIndicator 77 m22Adj x)
    (hcard : cardNat 77 x = 21) {i : Nat} (hi : i < 77) (hout : x i = 0) :
    sumN 77 (fun j => m22Adj i j * x j) = 6 :=
  hoffman_srg_tightness_outside (r := 2) (s := 6) m22_isSRG
    (Nat.succ_pos 76) (Nat.succ_pos 7) rfl rfl rfl hind (congrArg (22 * ·) hcard) hi hout

/-! ### 4. Higman-Sims Graph `srg(100, 22, 0, 6)` (`Hoffman ≤ 26`, exact `alpha = 22`) -/

def higmanSimsMask (i : Nat) : Nat :=
  if i < 100 then
    (if i < 50 then
    (if i < 25 then
      (if i < 12 then
        (if i < 6 then
          (if i < 3 then
            (if i < 1 then 8388606 else (if i < 2 then 163761393959666855023699034113 else 49828957082245518472075280385))
          else
            (if i < 4 then 59624377870287017471373213697 else (if i < 5 then 634605076861164984868800561153 else 85428903827343757705708830721)))
        else
          (if i < 9 then
            (if i < 7 then 326833172811473887214597832705 else (if i < 8 then 89808986765867185782998958081 else 169830072691909422282614767617))
          else
            (if i < 10 then 338886421050465831932460531713 else (if i < 11 then 670964067985875173589792063489 else 1228037123424783667977663807489))))
      else
        (if i < 18 then
          (if i < 15 then
            (if i < 13 then 1267649995765319594182115852289 else (if i < 14 then 634241181539642895844631379969 else 319505947398358112447596855297))
          else
            (if i < 16 then 161561531650132100560390717441 else (if i < 17 then 82170731680621032327849443329 else 322039140232183922686515216385)))
        else
          (if i < 21 then
            (if i < 19 then 99118109036838911873332019201 else (if i < 20 then 635104955336127406747427012609 else 43352383387036547176267251713))
          else
            (if i < 23 then (if i < 22 then 45264687940450345355267014657 else 178286383071582237456991256577) else (if i < 24 then 426007533321701326142874099714 else 724509566146732533507667705864)))))
    else
      (if i < 37 then
        (if i < 31 then
          (if i < 28 then
            (if i < 26 then 372659093308238320030768799760 else (if i < 27 then 228405170221090837616965410848 else 961338513329960677916024045610))
          else
            (if i < 29 then 488077544792123189486280245304 else (if i < 30 then 799109952288317161594356580428 else 261244491994648624277900894292)))
        else
          (if i < 34 then
            (if i < 32 then 954616341299903874518814556294 else (if i < 33 then 500215054671698063817577136276 else 694563121678256909715849314498))
          else
            (if i < 35 then 812553559162964483689839345888 else (if i < 36 then 733491652852529212521031287046 else 404192636432332152496582041868))))
      else
        (if i < 43 then
          (if i < 40 then
            (if i < 38 then 970608157791878313419621892388 else (if i < 39 then 143930221853646444985737331024 else 676882709392563332986331070816))
          else
            (if i < 41 then 956002869527193811122230952328 else (if i < 42 then 378812792405431855140514570674 else 802234863564431114616945705472)))
        else
          (if i < 46 then
            (if i < 44 then 131308914972633799730938905106 else (if i < 45 then 252542906174751741810503082520 else 683519446766826687093845312034))
          else
            (if i < 48 then (if i < 47 then 718276175701761480827797013060 else 794842206814033065946105643692) else (if i < 49 then 205654186958021904748925166272 else 715550537066103847756597560138))))))
  else
    (if i < 75 then
      (if i < 62 then
        (if i < 56 then
          (if i < 53 then
            (if i < 51 then 678406328898829742181256872832 else (if i < 52 then 397477897523548080103256785950 else 476183798798747006365047464996))
          else
            (if i < 54 then 120854526844947835106554307650 else (if i < 55 then 238691551416773452850729190472 else 476613583336929633904778880136)))
        else
          (if i < 59 then
            (if i < 57 then 199629936088229371060253246608 else (if i < 58 then 357073185910053700951196861600 else 357175934883286461326641923330))
          else
            (if i < 60 then 396499264260372967636442547472 else (if i < 61 then 237873081833774050233601771012 else 198206413124368753695517640304))))
      else
        (if i < 68 then
          (if i < 65 then
            (if i < 63 then 118889392662348100085347428096 else (if i < 64 then 15948149419312703730771314688 else 14239937233421254205506988042))
          else
            (if i < 66 then 30978119669493878791096846354 else (if i < 67 then 30138520684480863598699251760 else 23153347302556760105462270054)))
        else
          (if i < 71 then
            (if i < 69 then 26158736888010471312722028676 else (if i < 70 then 9053041006241531827897501912 else 25418269821678916519706306880))
          else
            (if i < 73 then (if i < 72 then 22608121754934908950099396992 else 14958039166753838727403506184) else (if i < 74 then 12578268690560964838920563232 else 7497757933457095750383307540)))))
    else
      (if i < 87 then
        (if i < 81 then
          (if i < 78 then
            (if i < 76 then 1987474047447351155579096068 else (if i < 77 then 1761404919179810039822322752 else 955655860405729416613743912))
          else
            (if i < 79 then 246016404291578069842398850 else (if i < 80 then 464602625288864942428164 else 386076861528188404125748)))
        else
          (if i < 84 then
            (if i < 82 then 472628720608371276320832 else (if i < 83 then 205724035928360687505490 else 361309243609074081247336))
          else
            (if i < 85 then 250473640878065530843264 else (if i < 86 then 142932871651936271093898 else 345546880433038280651008))))
      else
        (if i < 93 then
          (if i < 90 then
            (if i < 88 then 387687307759655785271576 else (if i < 89 then 229708891227742728696326 else 190250814760430579258000))
          else
            (if i < 91 then 114277698882033197519648 else (if i < 92 then 31451699642454286390272 else 25687092619424341038114)))
        else
          (if i < 96 then
            (if i < 94 then 14305450095132983432644 else (if i < 95 then 4095177187040438785544 else 7432393772860708876))
          else
            (if i < 98 then (if i < 97 then 6371001758948595872 else 3589813129137133826) else (if i < 99 then 1051594024571525696 else 1941388183223312)))))))
  else 0

def higmanSimsAdj : Nat → Nat → Int := adjOfMask higmanSimsMask
def higmanSimsWitMask : Nat := 8388606

theorem higmanSims_isSRG : IsSRG 100 22 0 6 higmanSimsAdj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 100 22 0 6 higmanSimsMask = true)

/-- Pure Hoffman-Delsarte Spectral Bound on Higman-Sims 100: `30 * |S| ≤ 800` -> `|S| ≤ 26`. -/
theorem higmanSims_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 100 higmanSimsAdj x) :
    cardNat 100 x ≤ 26 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 2) (s := 8) higmanSims_isSRG (Nat.succ_pos 99) (Nat.succ_pos 9) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 800 810 = true))

def hisG1 (i : Nat) : Nat :=
  if i < 100 then
    (if i < 50 then
    (if i < 25 then
      (if i < 12 then
        (if i < 6 then
          (if i < 3 then
            (if i < 1 then 1 else (if i < 2 then 0 else 23))
          else
            (if i < 4 then 27 else (if i < 5 then 35 else 31)))
        else
          (if i < 9 then
            (if i < 7 then 65 else (if i < 8 then 51 else 88))
          else
            (if i < 10 then 58 else (if i < 11 then 78 else 92))))
      else
        (if i < 18 then
          (if i < 15 then
            (if i < 13 then 85 else (if i < 14 then 67 else 64))
          else
            (if i < 16 then 82 else (if i < 17 then 43 else 41)))
        else
          (if i < 21 then
            (if i < 19 then 45 else (if i < 20 then 49 else 53))
          else
            (if i < 23 then (if i < 22 then 33 else 97) else (if i < 24 then 6 else 60)))))
    else
      (if i < 37 then
        (if i < 31 then
          (if i < 28 then
            (if i < 26 then 55 else (if i < 27 then 91 else 22))
          else
            (if i < 29 then 99 else (if i < 30 then 93 else 94)))
        else
          (if i < 34 then
            (if i < 32 then 15 else (if i < 33 then 96 else 4))
          else
            (if i < 35 then 90 else (if i < 36 then 13 else 56))))
      else
        (if i < 43 then
          (if i < 40 then
            (if i < 38 then 77 else (if i < 39 then 57 else 54))
          else
            (if i < 41 then 71 else (if i < 42 then 2 else 95)))
        else
          (if i < 46 then
            (if i < 44 then 8 else (if i < 45 then 89 else 18))
          else
            (if i < 48 then (if i < 47 then 47 else 98) else (if i < 49 then 84 else 16))))))
  else
    (if i < 75 then
      (if i < 62 then
        (if i < 56 then
          (if i < 53 then
            (if i < 51 then 34 else (if i < 52 then 20 else 87))
          else
            (if i < 54 then 11 else (if i < 55 then 79 else 86)))
        else
          (if i < 59 then
            (if i < 57 then 81 else (if i < 58 then 26 else 9))
          else
            (if i < 60 then 28 else (if i < 61 then 80 else 83))))
      else
        (if i < 68 then
          (if i < 65 then
            (if i < 63 then 24 else (if i < 64 then 32 else 5))
          else
            (if i < 66 then 17 else (if i < 67 then 72 else 21)))
        else
          (if i < 71 then
            (if i < 69 then 50 else (if i < 70 then 48 else 40))
          else
            (if i < 73 then (if i < 72 then 63 else 68) else (if i < 74 then 44 else 69)))))
    else
      (if i < 87 then
        (if i < 81 then
          (if i < 78 then
            (if i < 76 then 29 else (if i < 77 then 36 else 38))
          else
            (if i < 79 then 10 else (if i < 80 then 75 else 61)))
        else
          (if i < 84 then
            (if i < 82 then 52 else (if i < 83 then 14 else 62))
          else
            (if i < 85 then 42 else (if i < 86 then 3 else 59))))
      else
        (if i < 93 then
          (if i < 90 then
            (if i < 88 then 76 else (if i < 89 then 19 else 73))
          else
            (if i < 91 then 66 else (if i < 92 then 37 else 7)))
        else
          (if i < 96 then
            (if i < 94 then 39 else (if i < 95 then 30 else 74))
          else
            (if i < 98 then (if i < 97 then 70 else 12) else (if i < 99 then 46 else 25)))))))
  else 0

def hisG1Inv (i : Nat) : Nat :=
  if i < 100 then
    (if i < 50 then
    (if i < 25 then
      (if i < 12 then
        (if i < 6 then
          (if i < 3 then
            (if i < 1 then 1 else (if i < 2 then 0 else 41))
          else
            (if i < 4 then 85 else (if i < 5 then 33 else 64)))
        else
          (if i < 9 then
            (if i < 7 then 23 else (if i < 8 then 92 else 43))
          else
            (if i < 10 then 58 else (if i < 11 then 78 else 53))))
      else
        (if i < 18 then
          (if i < 15 then
            (if i < 13 then 97 else (if i < 14 then 35 else 82))
          else
            (if i < 16 then 31 else (if i < 17 then 49 else 65)))
        else
          (if i < 21 then
            (if i < 19 then 45 else (if i < 20 then 88 else 51))
          else
            (if i < 23 then (if i < 22 then 67 else 27) else (if i < 24 then 2 else 62)))))
    else
      (if i < 37 then
        (if i < 31 then
          (if i < 28 then
            (if i < 26 then 99 else (if i < 27 then 57 else 3))
          else
            (if i < 29 then 59 else (if i < 30 then 75 else 94)))
        else
          (if i < 34 then
            (if i < 32 then 5 else (if i < 33 then 63 else 21))
          else
            (if i < 35 then 50 else (if i < 36 then 4 else 76))))
      else
        (if i < 43 then
          (if i < 40 then
            (if i < 38 then 91 else (if i < 39 then 77 else 93))
          else
            (if i < 41 then 70 else (if i < 42 then 17 else 84)))
        else
          (if i < 46 then
            (if i < 44 then 16 else (if i < 45 then 73 else 18))
          else
            (if i < 48 then (if i < 47 then 98 else 46) else (if i < 49 then 69 else 19))))))
  else
    (if i < 75 then
      (if i < 62 then
        (if i < 56 then
          (if i < 53 then
            (if i < 51 then 68 else (if i < 52 then 7 else 81))
          else
            (if i < 54 then 20 else (if i < 55 then 39 else 25)))
        else
          (if i < 59 then
            (if i < 57 then 36 else (if i < 58 then 38 else 9))
          else
            (if i < 60 then 86 else (if i < 61 then 24 else 80))))
      else
        (if i < 68 then
          (if i < 65 then
            (if i < 63 then 83 else (if i < 64 then 71 else 14))
          else
            (if i < 66 then 6 else (if i < 67 then 90 else 13)))
        else
          (if i < 71 then
            (if i < 69 then 72 else (if i < 70 then 74 else 96))
          else
            (if i < 73 then (if i < 72 then 40 else 66) else (if i < 74 then 89 else 95)))))
    else
      (if i < 87 then
        (if i < 81 then
          (if i < 78 then
            (if i < 76 then 79 else (if i < 77 then 87 else 37))
          else
            (if i < 79 then 10 else (if i < 80 then 54 else 60)))
        else
          (if i < 84 then
            (if i < 82 then 56 else (if i < 83 then 15 else 61))
          else
            (if i < 85 then 48 else (if i < 86 then 12 else 55))))
      else
        (if i < 93 then
          (if i < 90 then
            (if i < 88 then 52 else (if i < 89 then 8 else 44))
          else
            (if i < 91 then 34 else (if i < 92 then 26 else 11)))
        else
          (if i < 96 then
            (if i < 94 then 29 else (if i < 95 then 30 else 42))
          else
            (if i < 98 then (if i < 97 then 32 else 22) else (if i < 99 then 47 else 28)))))))
  else 0

def hisG2 (i : Nat) : Nat :=
  if i < 100 then
    (if i < 50 then
    (if i < 25 then
      (if i < 12 then
        (if i < 6 then
          (if i < 3 then
            (if i < 1 then 23 else (if i < 2 then 1 else 13))
          else
            (if i < 4 then 15 else (if i < 5 then 19 else 29)))
        else
          (if i < 9 then
            (if i < 7 then 75 else (if i < 8 then 96 else 93))
          else
            (if i < 10 then 69 else (if i < 11 then 20 else 94))))
      else
        (if i < 18 then
          (if i < 15 then
            (if i < 13 then 39 else (if i < 14 then 77 else 50))
          else
            (if i < 16 then 21 else (if i < 17 then 56 else 80)))
        else
          (if i < 21 then
            (if i < 19 then 74 else (if i < 20 then 98 else 61))
          else
            (if i < 23 then (if i < 22 then 87 else 47) else (if i < 24 then 31 else 76)))))
    else
      (if i < 37 then
        (if i < 31 then
          (if i < 28 then
            (if i < 26 then 81 else (if i < 27 then 14 else 97))
          else
            (if i < 29 then 57 else (if i < 30 then 83 else 48)))
        else
          (if i < 34 then
            (if i < 32 then 53 else (if i < 33 then 36 else 49))
          else
            (if i < 35 then 16 else (if i < 36 then 64 else 25))))
      else
        (if i < 43 then
          (if i < 40 then
            (if i < 38 then 73 else (if i < 39 then 28 else 2))
          else
            (if i < 41 then 24 else (if i < 42 then 43 else 4)))
        else
          (if i < 46 then
            (if i < 44 then 58 else (if i < 45 then 79 else 92))
          else
            (if i < 48 then (if i < 47 then 86 else 62) else (if i < 49 then 11 else 45))))))
  else
    (if i < 75 then
      (if i < 62 then
        (if i < 56 then
          (if i < 53 then
            (if i < 51 then 7 else (if i < 52 then 0 else 84))
          else
            (if i < 54 then 82 else (if i < 55 then 40 else 46)))
        else
          (if i < 59 then
            (if i < 57 then 54 else (if i < 58 then 59 else 27))
          else
            (if i < 60 then 63 else (if i < 61 then 52 else 90))))
      else
        (if i < 68 then
          (if i < 65 then
            (if i < 63 then 42 else (if i < 64 then 9 else 33))
          else
            (if i < 66 then 67 else (if i < 67 then 71 else 41)))
        else
          (if i < 71 then
            (if i < 69 then 30 else (if i < 70 then 38 else 10))
          else
            (if i < 73 then (if i < 72 then 12 else 37) else (if i < 74 then 3 else 26)))))
    else
      (if i < 87 then
        (if i < 81 then
          (if i < 78 then
            (if i < 76 then 70 else (if i < 77 then 34 else 66))
          else
            (if i < 79 then 35 else (if i < 80 then 55 else 99)))
        else
          (if i < 84 then
            (if i < 82 then 17 else (if i < 83 then 85 else 89))
          else
            (if i < 85 then 5 else (if i < 86 then 51 else 8))))
      else
        (if i < 93 then
          (if i < 90 then
            (if i < 88 then 72 else (if i < 89 then 88 else 60))
          else
            (if i < 91 then 6 else (if i < 92 then 95 else 78)))
        else
          (if i < 96 then
            (if i < 94 then 44 else (if i < 95 then 91 else 68))
          else
            (if i < 98 then (if i < 97 then 18 else 65) else (if i < 99 then 22 else 32)))))))
  else 0

def hisG2Inv (i : Nat) : Nat :=
  if i < 100 then
    (if i < 50 then
    (if i < 25 then
      (if i < 12 then
        (if i < 6 then
          (if i < 3 then
            (if i < 1 then 51 else (if i < 2 then 1 else 39))
          else
            (if i < 4 then 73 else (if i < 5 then 42 else 84)))
        else
          (if i < 9 then
            (if i < 7 then 90 else (if i < 8 then 50 else 86))
          else
            (if i < 10 then 63 else (if i < 11 then 70 else 48))))
      else
        (if i < 18 then
          (if i < 15 then
            (if i < 13 then 71 else (if i < 14 then 2 else 26))
          else
            (if i < 16 then 3 else (if i < 17 then 34 else 81)))
        else
          (if i < 21 then
            (if i < 19 then 96 else (if i < 20 then 4 else 10))
          else
            (if i < 23 then (if i < 22 then 15 else 98) else (if i < 24 then 0 else 40)))))
    else
      (if i < 37 then
        (if i < 31 then
          (if i < 28 then
            (if i < 26 then 36 else (if i < 27 then 74 else 58))
          else
            (if i < 29 then 38 else (if i < 30 then 5 else 68)))
        else
          (if i < 34 then
            (if i < 32 then 23 else (if i < 33 then 99 else 64))
          else
            (if i < 35 then 76 else (if i < 36 then 78 else 32))))
      else
        (if i < 43 then
          (if i < 40 then
            (if i < 38 then 72 else (if i < 39 then 69 else 12))
          else
            (if i < 41 then 54 else (if i < 42 then 67 else 62)))
        else
          (if i < 46 then
            (if i < 44 then 41 else (if i < 45 then 93 else 49))
          else
            (if i < 48 then (if i < 47 then 55 else 22) else (if i < 49 then 30 else 33))))))
  else
    (if i < 75 then
      (if i < 62 then
        (if i < 56 then
          (if i < 53 then
            (if i < 51 then 14 else (if i < 52 then 85 else 60))
          else
            (if i < 54 then 31 else (if i < 55 then 56 else 79)))
        else
          (if i < 59 then
            (if i < 57 then 16 else (if i < 58 then 28 else 43))
          else
            (if i < 60 then 57 else (if i < 61 then 89 else 20))))
      else
        (if i < 68 then
          (if i < 65 then
            (if i < 63 then 47 else (if i < 64 then 59 else 35))
          else
            (if i < 66 then 97 else (if i < 67 then 77 else 65)))
        else
          (if i < 71 then
            (if i < 69 then 95 else (if i < 70 then 9 else 75))
          else
            (if i < 73 then (if i < 72 then 66 else 87) else (if i < 74 then 37 else 18)))))
    else
      (if i < 87 then
        (if i < 81 then
          (if i < 78 then
            (if i < 76 then 6 else (if i < 77 then 24 else 13))
          else
            (if i < 79 then 92 else (if i < 80 then 44 else 17)))
        else
          (if i < 84 then
            (if i < 82 then 25 else (if i < 83 then 53 else 29))
          else
            (if i < 85 then 52 else (if i < 86 then 82 else 46))))
      else
        (if i < 93 then
          (if i < 90 then
            (if i < 88 then 21 else (if i < 89 then 88 else 83))
          else
            (if i < 91 then 61 else (if i < 92 then 94 else 45)))
        else
          (if i < 96 then
            (if i < 94 then 8 else (if i < 95 then 11 else 91))
          else
            (if i < 98 then (if i < 97 then 7 else 27) else (if i < 99 then 19 else 80)))))))
  else 0

def hisStep (i : Nat) : Nat :=
  if i < 100 then
    (if i < 50 then
    (if i < 25 then
      (if i < 12 then
        (if i < 6 then
          (if i < 3 then
            (if i < 1 then 0 else (if i < 2 then 1 else 1))
          else
            (if i < 4 then 2 else (if i < 5 then 2 else 1)))
        else
          (if i < 9 then
            (if i < 7 then 2 else (if i < 8 then 1 else 1))
          else
            (if i < 10 then 2 else (if i < 11 then 2 else 1))))
      else
        (if i < 18 then
          (if i < 15 then
            (if i < 13 then 1 else (if i < 14 then 2 else 2))
          else
            (if i < 16 then 1 else (if i < 17 then 1 else 1)))
        else
          (if i < 21 then
            (if i < 19 then 1 else (if i < 20 then 1 else 1))
          else
            (if i < 23 then (if i < 22 then 1 else 1) else (if i < 24 then 2 else 1)))))
    else
      (if i < 37 then
        (if i < 31 then
          (if i < 28 then
            (if i < 26 then 2 else (if i < 27 then 2 else 2))
          else
            (if i < 29 then 2 else (if i < 30 then 2 else 2)))
        else
          (if i < 34 then
            (if i < 32 then 1 else (if i < 33 then 1 else 2))
          else
            (if i < 35 then 1 else (if i < 36 then 2 else 1))))
      else
        (if i < 43 then
          (if i < 40 then
            (if i < 38 then 1 else (if i < 39 then 1 else 1))
          else
            (if i < 41 then 1 else (if i < 42 then 2 else 1)))
        else
          (if i < 46 then
            (if i < 44 then 2 else (if i < 45 then 1 else 2))
          else
            (if i < 48 then (if i < 47 then 1 else 1) else (if i < 49 then 2 else 2))))))
  else
    (if i < 75 then
      (if i < 62 then
        (if i < 56 then
          (if i < 53 then
            (if i < 51 then 2 else (if i < 52 then 2 else 1))
          else
            (if i < 54 then 2 else (if i < 55 then 2 else 2)))
        else
          (if i < 59 then
            (if i < 57 then 2 else (if i < 58 then 1 else 2))
          else
            (if i < 60 then 1 else (if i < 61 then 2 else 2))))
      else
        (if i < 68 then
          (if i < 65 then
            (if i < 63 then 2 else (if i < 64 then 2 else 2))
          else
            (if i < 66 then 2 else (if i < 67 then 2 else 1)))
        else
          (if i < 71 then
            (if i < 69 then 1 else (if i < 70 then 1 else 1))
          else
            (if i < 73 then (if i < 72 then 2 else 1) else (if i < 74 then 2 else 2)))))
    else
      (if i < 87 then
        (if i < 81 then
          (if i < 78 then
            (if i < 76 then 2 else (if i < 77 then 2 else 2))
          else
            (if i < 79 then 1 else (if i < 80 then 1 else 1)))
        else
          (if i < 84 then
            (if i < 82 then 1 else (if i < 83 then 2 else 1))
          else
            (if i < 85 then 1 else (if i < 86 then 2 else 2))))
      else
        (if i < 93 then
          (if i < 90 then
            (if i < 88 then 2 else (if i < 89 then 1 else 1))
          else
            (if i < 91 then 1 else (if i < 92 then 2 else 1)))
        else
          (if i < 96 then
            (if i < 94 then 1 else (if i < 95 then 1 else 2))
          else
            (if i < 98 then (if i < 97 then 2 else 1) else (if i < 99 then 2 else 2)))))))
  else 0


theorem higmanSims_sub0_eq_m22 :
    ∀ a, a < 77 → ∀ b, b < 77 →
      higmanSimsAdj (23 + a) (23 + b) = m22Adj a b :=
  fun a ha b hb =>
    bitAt_eq_of_bitAtB_eq (allN2_spec (rfl : allN 77 (fun i => allN 77 (fun j =>
      bitAtB (higmanSimsMask (23 + i)) (23 + j) == bitAtB (m22Mask i) j)) = true) a ha b hb)

/-- Exact Independence Upper Bound `alpha(Higman-Sims_100) ≤ 22` via Vertex-Transitive Lifting
    from `N^c(0) = M22_77` (`alpha(M22_77) ≤ 21`)! -/
theorem higmanSims_exact_upper {x : Nat → Int} (hind : IsIndepIndicator 100 higmanSimsAdj x) :
    cardNat 100 x ≤ 22 := by
  have h1 : IsGraphAut 100 higmanSimsAdj hisG1 hisG1Inv :=
    isGraphAut_of_check (rfl : checkGraphAut 100 higmanSimsMask hisG1 hisG1Inv = true)
  have h2 : IsGraphAut 100 higmanSimsAdj hisG2 hisG2Inv :=
    isGraphAut_of_check (rfl : checkGraphAut 100 higmanSimsMask hisG2 hisG2Inv = true)
  have hw := walkToZero_of_check (rfl : checkWalkToZero 100 9 hisG1 hisG2 hisStep = true)
  have hlt : ∀ a, a < 77 → 23 + a < 100 :=
    fun a ha => nat_lt_of_blt (allN_spec (rfl : allN 77 (fun i => Nat.blt (23 + i) 100) = true) a ha)
  have hinj : ∀ a, a < 77 → ∀ b, b < 77 → 23 + a = 23 + b → a = b :=
    fun _ _ _ _ heq => n_add_left_cancel heq
  have hinv : ∀ u, u < 100 → u ≠ 0 → higmanSimsAdj 0 u = 0 →
      u - 23 < 77 ∧ 23 + (u - 23) = u := by
    have hchk := allN_spec (rfl : allN 100 (fun u =>
      Nat.beq u 0 || bitAtB (higmanSimsMask 0) u ||
      (Nat.blt (u - 23) 77 && Nat.beq (23 + (u - 23)) u)) = true)
    intro u hu hne hA0
    have hc := hchk u hu
    have hu0 : Nat.beq u 0 = false := by
      cases hb : Nat.beq u 0 with
      | false => rfl
      | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    have hbit : bitAtB (higmanSimsMask 0) u = false := by
      cases hb : bitAtB (higmanSimsMask 0) u with
      | false => rfl
      | true =>
        have h10 : (1 : Int) = 0 := (bitAt_eq_one_of_true hb).symm.trans hA0
        exact False.elim (Nat.noConfusion (Int.ofNat.inj h10))
    rw [hu0, hbit] at hc
    exact ⟨nat_lt_of_blt (bool_and_left hc), Nat.eq_of_beq_eq_true (bool_and_right hc)⟩
  have hsub : ∀ z : Nat → Int,
      IsIndepIndicator 77 (fun a b => higmanSimsAdj (23 + a) (23 + b)) z → cardNat 77 z ≤ 21 := by
    intro z hz
    have hz' : IsIndepIndicator 77 m22Adj z := by
      refine ⟨hz.1, fun a ha b hb hne => hz.2 a ha b hb (by
        change higmanSimsAdj (23 + a) (23 + b) ≠ 0
        rw [higmanSims_sub0_eq_m22 a ha b hb]; exact hne)⟩
    exact m22_hoffman_upper hz'
  exact vertex_transitive_sub_srg_lifting (Nat.succ_pos 99) h1 h2 hw (fun a => 23 + a) (fun u => u - 23) hlt hinj hinv hsub hind

theorem higmanSims_witness :
    IsIndepIndicator 100 higmanSimsAdj (fun i => bitAt higmanSimsWitMask i) ∧
    cardNat 100 (fun i => bitAt higmanSimsWitMask i) = 22 :=
  indepWitness_of_check (rfl : checkIndepWitness 100 22 higmanSimsMask higmanSimsWitMask = true)

end HoffmanDelsarte
