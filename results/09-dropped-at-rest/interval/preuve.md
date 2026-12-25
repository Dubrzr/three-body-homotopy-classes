# Trois masses égales lâchées sans vitesse : une infinité de mouvements périodiques sans collision

## 1. Les énoncés

Problème plan des trois corps, loi de Newton, G = 1, masses 1, 1, 1, centre de masse fixe. Une **chute libre** est une solution dont toutes les vitesses sont nulles à un certain instant, l'**arrêt** (« brake orbit »). Son moment cinétique est nul. Par changement d'échelle, on prend l'énergie E = −1. Un **alignement** est un instant où les trois corps sont sur une droite.

**Théorème A.** Pour tout entier k ≥ 17, il existe une chute libre périodique, sans collision, dont deux arrêts consécutifs sont séparés par exactement k alignements. Les deux triangles à l'arrêt sont images l'un de l'autre dans un miroir, deux corps étant échangés si k est pair.

Il réunit deux familles : k = 2N − 1 pour N ≥ 10 (points 4 et 5) et k = 2N pour N ≥ 18 (point 5 bis), où le corps 3 s'éloigne une fois et revient ; et dix cas isolés, k = 17 et k = 18, 20, 22, …, 34 (point 5 ter).

**Théorème B.** Pour toute liste finie (m_1, …, m_K) d'entiers impairs m_k ≥ 261 001, il existe une chute libre périodique, sans collision, telle qu'entre deux arrêts le corps 3 fait K excursions, la k-ième comptant exactement m_k alignements. Ces deux arrêts sont consécutifs, sauf peut-être si la liste est formée de plusieurs blocs, une même liste plus courte alternativement à l'endroit et retournée, comme (m, m) : elle ne l'est pas, par exemple, dès que m_1 diffère de tous les autres m_k. De même, pour toute liste infinie (m_1, m_2, …), il existe une chute libre sans collision, définie pour tout temps, qui fait ces excursions dans cet ordre. Si la liste n'est pas bornée, le mouvement est oscillatoire : la plus grande distance n'est pas bornée, mais elle redescend une infinité de fois sous une valeur fixe.

**Corollaire.** Il existe une infinité de chutes libres périodiques sans collision à masses égales. Le nombre N(k) de celles qui ont k alignements entre deux arrêts consécutifs, c'est-à-dire par demi-période (la notation de l'article cité ci-dessous), est au moins 1 pour tout k ≥ 17, et croît au moins exponentiellement avec k : dans le théorème B, il y a en tout m_1 + … + m_K + 6K alignements, et K peut être pair ou impair. Pour les k de la forme 265 + 578m, Coq a contrôlé une telle croissance (point 7 bis).

**Ce qui était connu.** La question « Are there infinitely many periodic non-collision brake orbits for the equal mass three-body problem? » est posée par Hristov, Hristova, Montgomery et Trettel (arXiv 2612.31057, 18 décembre 2026), qui jugent la réponse affirmative probable. C'est la première des sept questions de l'article. La troisième est « Are there bounded aperiodic brake orbits? », avec la réponse « probablement oui, à masses égales » : voir le point 7. Li et Liao (2019) avaient simulé 30 de ces mouvements à masses égales, et Hristov, Hristova, Dmitrašinović et Tanikawa (arXiv 2308.16159, 2023) 12 409 ; ces derniers remarquent qu'un théorème de Birkhoff et Lewis donnerait une infinité d'orbites près de chaque orbite stable, sans le démontrer dans un cas précis. Dans le sous-problème isocèle, avec des chocs, une infinité d'orbites périodiques est connue depuis Simó (1981). Tanikawa et Umehara (1998) ont annoncé, d'après des simulations, des mouvements oscillatoires partant de l'arrêt à masses égales.

## 2. Deux symétries

(a) *Arrêt.* Si toutes les vitesses sont nulles à l'instant 0, alors q(−t) = q(t) : les deux membres sont solutions et coïncident en t = 0 avec leurs vitesses. Si elles s'annulent aussi à l'instant T > 0, alors q(T + t) = q(T − t), donc q est périodique, de période 2T.

(b) *Alignement à vitesses perpendiculaires.* Si, à l'instant τ, les trois corps sont alignés et leurs vitesses perpendiculaires à la droite, soit ρ la réflexion par rapport à cette droite. Alors q(τ + s) = ρ q(τ − s). Si de plus les vitesses sont nulles à l'instant 0, elles le sont à l'instant 2τ, et q est périodique de période 4τ.

(c) *Triangle isocèle.* Soit ξ = q_2 − q_1 et η = q_3 − (q_1 + q_2)/2. Si, à l'instant τ, η ⊥ ξ, ξ' ∥ η et η' ⊥ η, soit ρ la réflexion d'axe η et σ l'échange des corps 1 et 2. Alors q(τ + s) = ρσ q(τ − s) : à s = 0, ρσ change ξ en −ρξ = ξ et η en ρη = η, et les vitesses −ξ' en ρξ' = ξ', −η' en −ρη' = η'. Si de plus les vitesses sont nulles à l'instant 0, elles le sont à l'instant 2τ, et q est périodique de période 4τ. L'instant τ n'est pas un alignement.

## 3. Les notations

Celles de la preuve du résultat VII (dossier voisin) : ξ = q_2 − q_1, η = q_3 − (q_1 + q_2)/2, r = |ξ|, R = |η|, c = ξ × ξ', h = |η'|²/2 − 3/R, e et f les vecteurs de Laplace de la binaire et du corps 3, w = e × f, g = e · f, χ l'angle de η vers ξ. On utilise le **lemme de la zone lointaine** du même texte (point 6), qui vaut pour toute solution d'énergie −1 et de moment nul, avec ses constantes recalculées ici pour les nouvelles fenêtres (`lointain2.py`, `lointainF.py`).

Les triangles à l'arrêt d'énergie −1 forment une famille à deux paramètres : u = r12 et v ∈ ]0,1[, avec r13 = 1/(γv), r23 = 1/(γ(1 − v)), γ = 1 − 1/u.

Près de u = 2,8336986, v = 0,4626289 se trouve un triangle d'où le corps 3 part à l'infini avec une vitesse qui tend vers 0, et avec w = 0.

## 4. Théorème A, pour N ≥ 244

**La fenêtre.** Une famille polynomiale de triangles à l'arrêt, (y1, y2) ∈ [−1, 1]² (fichier `carte2.txt`), telle que w ≈ 0,015 y1 et h ≈ −0,033 + 0,037 y2 à la sortie.

**Ce que l'ordinateur certifie** (`fen2.cpp`, poids ≤ 14, 120 monômes, 3 250 pas ; même méthode que pour le résultat VII) : tous ces mouvements atteignent R ≥ 25,15 avec R' ≥ 0,312, sans collision (distances ≥ 0,0375), après la même suite de 55 alignements 2, 1, 3, 2, 1, 2, 1, 2, … ; à cet instant t0(y),

- si y1 = 1, w ≥ 0,01489 ; si y1 = −1, w ≤ −0,01447 ;
- si y2 = 1, h ≥ 0,00397 ; si y2 = −1, h ≤ −0,06997.

**Le lemme** donne, au-delà de R = 25 : w varie d'au plus 0,00847, h d'au plus 7,3·10⁻⁵, R'' < 0 et χ croît strictement.

**Deux équations.** Soit t_a(y) le premier instant après t0 où R' = 0 (+∞ s'il n'y en a pas). Soit χ_N la valeur relevée de χ au N-ième alignement (la suite des alignements avant t0 étant la même pour tous les y, χ se relève continûment). On pose t_s = min(t_a, instant où χ = χ_N + π). C'est une fonction continue, les deux croisements étant transverses. On cherche y tel que

    w(t_s) = 0,     χ(t_s) = χ_N.

- Si y1 = ±1, w(t_s) a le signe de y1, car 0,01447 > 0,00847.
- Si y2 = 1, h > 0 pour toujours, il n'y a pas de sommet, et χ(t_s) = χ_N + π > χ_N.
- Si y2 = −1, h ≤ −0,0699 jusqu'au sommet. De d/dt(RR') = 2h + 3/R + F·η on tire que la montée dure au plus 138,1, donc que la binaire y fait au plus 188 alignements : χ(t_s) < χ_N dès que N ≥ 55 + 188 + 1 = 244.

Le théorème de Poincaré et Miranda en dimension 2 donne un zéro commun. Alors t_s = t_a (sinon χ vaudrait χ_N + π) : R' = 0. Donc η' ⊥ η, et f = (η' × c_o)/3 − η/R est parallèle à η. Comme w = 0 et f ≠ 0, e est parallèle à η. Comme χ = χ_N, ξ est parallèle à η, donc à e, et e = (ξ' × c)/2 − ξ/r donne ξ' ⊥ ξ (c ≠ 0). Les trois corps sont alignés, à vitesses perpendiculaires à la droite. Le point 2(b) conclut, avec τ = t_a, et le compte des alignements est N avant et à l'instant τ, donc 2N − 1 entre les deux arrêts.

**Deux arrêts consécutifs ?** Les arrêts forment un ensemble sZ (l'ensemble est stable par les symétries autour de ses points). Si s était plus petit que 2τ, on aurait 2τ = ks avec k ≥ 2. Pour k pair, τ serait un arrêt, or c ≠ 0 en τ. Pour k impair ≥ 3, la distance R prendrait en s/2 < τ la même valeur qu'en τ, avec R' = 0 ; mais R(τ) est la plus grande valeur sur [0, τ], atteinte seulement en τ. Donc s = 2τ.

## 5. Théorème A, pour 10 ≤ N ≤ 243

Chaque mouvement est certifié à part (`excursionF.cpp`, journaux `chutes_*.txt`) par la méthode de Newton à intervalles : les inconnues sont les états aux N premiers alignements ; le départ est un triangle à l'arrêt, l'arrivée le N-ième alignement avec des vitesses perpendiculaires. Les suites d'alignements sont contrôlées. Pour N ≤ 9, la recherche ne trouve plus rien : la plus petite distance vaut 0,0093 pour N = 10 et la famille semble finir par une collision.

## 5 bis. Théorème A, nombres pairs k = 2N, N ≥ 18

Près de u = 2,1313682, v = 0,4198535 se trouve un autre triangle d'où le corps 3 part à l'infini avec une vitesse qui tend vers 0, cette fois avec g = e · f = 0. Son mot commence par 2, 1, 3, 2, 1, 3, 2, 3, 2, 1, 2, 3, puis 1 et 2 alternent.

**N ≥ 251.** Même méthode qu'au point 4. La fenêtre (`cartePaire.txt`) est telle que g ≈ 0,015 y1 et h ≈ −0,033 + 0,037 y2 à la sortie. L'ordinateur certifie (`fen2.cpp`, poids ≤ 14, 4 128 pas) que tous ces mouvements atteignent R ≥ 25,24 avec R' ≥ 0,311, sans collision (distances ≥ 0,0052), après la même suite de 65 alignements, et qu'alors

- si y1 = 1, g ≥ 0,01487 ; si y1 = −1, g ≤ −0,01484 ;
- si y2 = 1, h ≥ 0,00398 ; si y2 = −1, h ≤ −0,06999.

Le lemme de la zone lointaine (`lointain2g.py`) donne, au-delà de R = 25 : g varie d'au plus 0,00826 (la borne de w vaut aussi pour g, car |Δ(e·f)| ≤ ε_e|f| + |e|ε_f + ε_eε_f), h d'au plus 5,4·10⁻⁵, et sur la face y2 = −1 la montée compte au plus 185,4 alignements. On pose t_s = min(t_a, instant où χ = χ_N + 3π/2) et on cherche

    g(t_s) = 0,     χ(t_s) = χ_N + π/2.

Les signes sur les quatre faces sont fixes dès que N ≥ 65 + 185,4 + 1, donc pour N ≥ 251, et le théorème de Poincaré et Miranda donne un zéro. Alors t_s = t_a, donc R' = 0, η' ⊥ η et f ∥ η. Comme χ = χ_N + π/2, ξ ⊥ η. Comme g = 0 et f ≠ 0, e ⊥ η, donc e ∥ ξ (ou e = 0). L'égalité e = (ξ' × c)/2 − ξ/r donne ξ' × c ∥ ξ, donc ξ' ⊥ ξ, c'est-à-dire ξ' ∥ η. Le point 2(c) conclut avec τ = t_a : N alignements avant τ, N après.

**18 ≤ N ≤ 251.** Chaque mouvement est certifié à part (`paireF.cpp`, journal `chutes_paires.txt`) : les inconnues sont le triangle à l'arrêt, les états aux N premiers alignements et le triangle isocèle ; les équations relient chaque état au suivant, et le dernier alignement à celui que l'on obtient en partant du triangle isocèle, renversé et échangé. Pas de choc : pendant chaque vol, le programme contrôle, avec toutes les marges, que deux des trois variables régularisées ne s'annulent jamais en même temps. Les distances affichées sont celles de la trajectoire centrale.

**Deux arrêts consécutifs ?** Comme au point 4, 2τ = ms, et m est impair puisque c ≠ 0 en τ. Le mot entre 0 et 2τ est alors formé de m blocs, chacun égal au premier ou à son renversé : tous ont le même nombre de lettres 3. Or ce mot en contient huit. Donc m = 1. Le même argument vaut pour la famille impaire, dont le mot contient deux fois la lettre 3. `blocs.py` le vérifie aussi directement, mot par mot, pour tous les mouvements certifiés un par un.

## 5 ter. Dix cas isolés

k = 17 (`chute17.txt`, par `excursionF.cpp`) et k = 18, 20, 22, …, 34 (`chutes_paires_petites.txt`, par `paireF.cpp`, le sommet du triangle isocèle étant numéroté 3) sont certifiés un par un. Certains passent près d'une collision (distance 0,0004 pour k = 17), sans gêne pour le calcul, fait en variables régularisées.

En dessous de 17, un balayage du plan des triangles (`petits.cpp`, sans valeur de preuve) n'a trouvé que k = 9, 11, 12, 13 et 15, eux aussi certifiés (`chutes_courtes.txt`, `chutes_paires_petites.txt`).

## 6. Théorème B

**La fenêtre N.** Autour du même triangle, on prend une fenêtre de dimension 4 dans le niveau d'énergie −1 : états z(y), y ∈ [−1, 1]⁴, donnés par quatre polynômes de degré 3 (`carteF7c.txt`) : u et v, symétriques par l'échange P : (y1, y2, y3, y4) → (y2, y1, y4, y3), et deux composantes d'impulsion t1, t2, antisymétriques par P. On a donc exactement

    renverser le temps à partir de z(y), c'est partir de z(Py),        (6.1)

et z(y) est à l'arrêt quand y1 = y2 et y3 = y4.

On pose U = (c − c*)/2 + w/(2κ), S = (c − c*)/2 − w/(2κ), c* = 0,909969, κ = 1,142061 (l'orientation est choisie pour que c > 0). Le renversement du temps suivi d'une image dans un miroir échange U et S.

**Ce que l'ordinateur certifie** (`fenalgF.cpp`, poids ≤ 9, 245 monômes, 5 458 pas) : pour tout y, le corps 3 atteint R ≥ 50,36 avec R' ≥ 0,339, sans collision (distances ≥ 0,0422), après la même suite de 129 alignements ; à cet instant,

- |S| ≤ 0,003028 ; si y1 = ±1, |U| ≥ 0,006402, avec un signe fixe sur chacune des deux faces ;
- si y3 = 1, h ≥ 0,000110 ; si y3 = −1, h ≤ −0,001710 ;
- g = e · f reste à moins de 0,023 de −0,415. Son signe est donc fixe : comme pour le résultat VII, c'est ce qui rend le recollement unique et décide de la parité de n.

**Le lemme**, à partir de R = 50 : U et S varient d'au plus 0,001505, h d'au plus 7·10⁻⁶, et une excursion partie avec h ≤ −0,0016995 fait au plus 260 696 demi-tours (on tronque h à l'intervalle [−0,0016995 ; 0,0000105]). La condition décisive est satisfaite :

    0,006402  >  0,003028 + 2 × 0,001505 = 0,006038.

**Enchaînement.** Comme pour le résultat VII, relier z ∈ N à l'image dans un miroir de z' ∈ N, avec n demi-tours de la binaire (n pair, voir la remarque sur la parité dans ce texte), donne quatre équations. Leurs signes sur les faces sont commandés par y1 et y3 de z, y2 et y4 de z'.

*Liste finie.* On prend K + 1 fenêtres. Dans la première et la dernière, on se restreint aux états à l'arrêt : y = (Y1, Y1, Y3, Y3), deux inconnues au lieu de quatre. Il y a 2 + 4(K − 1) + 2 = 4K inconnues, 4K équations, et chaque inconnue commande une seule équation : Y1 et Y3 de la première commandent celles que commandaient y1 et y3, Y1 et Y3 de la dernière celles que commandaient y2 et y4. Le théorème de Poincaré et Miranda donne une solution à l'arrêt en deux instants. Elle est périodique, par le point 2(a).

*Liste infinie.* On fait tendre K vers l'infini, comme dans le texte du résultat VII, avec la première fenêtre toujours à l'arrêt.

**Compte.** Près de chaque fenêtre on lit … 1, 2, 3, 1, 2 | 2, 1, 3, 2, 1, … : les lettres 3 séparent les excursions, et chaque excursion compte un nombre impair d'alignements, m = n + 249. Tout entier impair m ≥ 261 001 est atteint ; le calcul donne déjà m ≥ 260 949.

**Croissance exponentielle.** Prenons des listes où m_1 diffère de tous les autres m_k. Le mouvement ne peut pas avoir d'arrêt intermédiaire en un temps qui divise l'intervalle : la liste serait formée de blocs alternativement retournés, et m_1 y reparaîtrait. Deux listes différentes donnent des mouvements différents, sauf si l'une est l'autre retournée. Le nombre de telles listes de somme k croît exponentiellement avec k.

## 7. Ce que Coq a contrôlé

Dossier `preuve-coq-chutes` : pour tout n ≥ 0, une chute libre périodique avec exactement 265 + 16n alignements entre deux arrêts consécutifs (`ChuteLibre9.v`) ; pour toute suite infinie d'entiers naturels (e_j), une chute libre sans collision dont les alignements se groupent en paquets de 265 + 16e_0, 265 + 16e_1, …, et qui ne s'arrête plus si la suite n'est pas périodique ; pour toute liste finie, une chute libre périodique de même forme (`DicteeLibre9.v`) ; une borne commune à tous ces mouvements, et donc, avec une suite qui n'est pas périodique, une chute libre bornée qui ne se répète jamais (`Bornes9.v`), pas même à une rotation, une réflexion ou un échange des corps près, puisque ces opérations gardent les vitesses nulles et qu'il n'y a pas d'autre arrêt : c'est une réponse à la troisième question de l'article. La méthode est celle du résultat VI, sans zone lointaine : elle ne dépend pas de ce texte.

## 7 bis. Sept compléments au résultat de Coq

**Leur nombre croît au moins exponentiellement le long des k = 265 + 578m** (`Expo9.v`, accepté par Coq). Pour tout entier m ≥ 0 et tout mot b de m bits, il existe une chute libre périodique sans collision, d'énergie −1, à l'arrêt aux instants 0 et P et jamais entre les deux, avec exactement 265 + 578m alignements entre ces arrêts. On lui dicte la liste 0, puis (1, 2) ou (2, 1) selon chaque bit : la somme ne dépend pas du mot. Les places où le même corps revient au milieu deux fois de suite codent cette liste. Le premier paquet, de 265 alignements, est le seul de cette taille : il dit par quel bout lire. Une similitude, un miroir, un échange des corps, un décalage ou un renversement du temps ne change donc pas le mot, et les 2^m mots donnent 2^m mouvements différents : N(265 + 578m) ≥ 2^m. (Cette dernière phrase est tirée à la main de l'énoncé. `Nombre9.v` donne de même N(530 + 32n) ≥ n.) Il n'y a pas d'arrêt intermédiaire : ce serait un centre de symétrie de la suite des vols, et il faudrait un second paquet de 265 alignements, image du premier, là où il n'y en a pas.

**Une infinité non dénombrable** (`Continuum9.v`, accepté par Coq). Il existe une borne M telle que, pour toute suite T_0, T_1, T_2, … de triplets de nombres, il existe une chute libre sans collision, d'énergie −1, dont les coordonnées restent entre −M et M, qui n'est à l'arrêt à aucun autre instant, ne se répète jamais, et dont les trois côtés au départ ne forment aucun des T_n, dans aucun ordre. À énergie fixée, deux triangles à l'arrêt semblables sont égaux : aucune liste ne contient donc toutes les formes de triangles qui donnent un tel mouvement. C'est l'argument de la diagonale. La suite dictée se lit sur le mouvement, et deux départs à l'arrêt de mêmes côtés donnent la même suite : on dicte une suite qui diffère de celle de T_0 à la première place, de celle de T_1 à la deuxième, et ainsi de suite. (Dans Coq, chaque triplet occupe douze places, pour ses six ordres et ses deux orientations.)

**Aussi près qu'on veut** (`Sensible9.v`, accepté par Coq). Il existe une borne M telle que, pour tout entier n ≥ 0, il existe une chute libre périodique q, sans collision, d'énergie −1, avec exactement 265 + 16n alignements entre deux arrêts, et pour tout ε > 0 une seconde chute libre sans collision, elle aussi d'énergie −1, dont le départ diffère de celui de q d'au plus ε, coordonnée par coordonnée, qui reste entre −M et M, ne s'arrête plus jamais et ne se répète jamais. L'énergie commune est essentielle : sans elle, on pourrait rapprocher les départs de deux mouvements sans rapport en les rétrécissant. On dicte à la seconde la suite n, n, …, n, n + 1, n, n, … avec beaucoup de n avant le n + 1 : les deux suites de vols coïncident longtemps, donc la contraction rapproche les états, et la solution dépend continûment de son départ (`Voisin9.v`).

**Les deux sortes de départs sont entremêlées** (`Dense9.v`, accepté par Coq). Il existe une borne M telle que, pour toute suite infinie e_0, e_1, … d'entiers naturels, il existe une chute libre q dictée par cette suite, entre −M et M, sans collision, d'énergie −1, et, pour tout ε > 0, deux autres chutes libres sans collision, d'énergie −1, dont les départs diffèrent de celui de q d'au plus ε : l'une est périodique, l'autre reste entre −M et M, ne s'arrête plus jamais et ne se répète jamais. Pour la première, on garde la liste e_0, …, e_N, avec N assez grand : elle donne un second arrêt après son dernier paquet. Pour la seconde, on fait suivre cette liste de 1, 0, 0, 0, …

**Un seul mouvement les refait tous** (`Univers9.v`, accepté par Coq). Il existe une chute libre q bornée, sans collision, d'énergie −1, telle que, pour tout entier n ≥ 0, il y ait une chute libre périodique à 265 + 16n alignements entre deux arrêts que q refait, à une rotation et un échange des corps près : positions et vitesses, à ε près et pendant une durée D, quels que soient ε > 0 et D, et à des dates aussi tardives qu'on veut. On dicte à q une suite qui contient chaque entier n en blocs aussi longs qu'on veut. Au milieu d'un tel bloc, la suite des vols coïncide longtemps, dans les deux sens, avec celle du mouvement périodique, et la contraction rapproche les états ; la solution dépend continûment de son départ, donc q suit ensuite le mouvement périodique pendant la durée voulue. L'énoncé en termes de corps et la durée D viennent de la relecture.

**Toutes instables** (démontré à la main, à partir d'un lemme contrôlé par Coq). La deuxième question de l'article est « Is every periodic brake orbit linearly unstable? ». Voici une réponse pour cette famille seulement.

*Énoncé.* Soit une chute libre périodique donnée par `listes_dictees` ou `ChuteLibre9.v`, avec k alignements entre les arrêts 0 et P. 2P est une période, et compte 2k alignements. À énergie et moment cinétique fixés, à une rotation près, elle a quatre multiplicateurs de Floquet. Deux ont un module au moins égal à (64/63)^(2k), et les deux autres sont leurs inverses. Elle est donc linéairement instable, et même hyperbolique. Pour k = 265, (64/63)^530 > 4 200.

*Preuve.* Coq réalise une suite de vols comme point fixe d'une application T. L'inconnue est u = (z_l, s_l), l ∈ Z : z_l ∈ [−1, 1]⁴ donne l'état au l-ième alignement dans sa boîte, s_l ∈ [−1, 1] la durée du l-ième vol. La composante l de T(u) ne dépend que de u_(l−1), u_l et u_(l+1). Elle s'écrit u − C·res(u), où C est formée de matrices 5 × 5 et où res(u) = 0 exprime que le vol parti de z_l arrive en z_(l+1). Coq contrôle (`contr` dans `Appli6.v`, puis `TX2` dans `Point6.v`) que T a pour constante de Lipschitz 63/64 pour la norme du maximum. Les vols évitent les chocs, donc res est analytique au voisinage des boîtes, et la dérivée A de T au point fixe vérifie ‖A‖ ≤ 63/64 : sur chaque ligne de A, la somme des valeurs absolues est au plus 63/64. (Si le point fixe touche le bord d'une boîte, la borne s'obtient par continuité depuis l'intérieur.) Les cartes des boîtes sont inversibles : un vecteur du noyau de l'une d'elles donnerait un point fixe non nul de A, ce qu'exclut ‖A‖ < 1.

Une orbite périodique donne une suite de vols périodique, de période 2k. Par unicité du point fixe, z et s ont la même période. Soit D la dérivée, en z_0, de l'application de premier retour après 2k vols, et δ_0 un vecteur propre complexe de D, de valeur propre λ. On transporte δ_0 par les dérivées des vols, dans les deux sens du temps : on obtient δ_l, et la variation τ_l de la durée. Alors v_l = (δ_l, τ_l) vérifie l'équation linéarisée des vols, donc A v = v, et v_(l+2k) = λ v_l. Posons ρ = |λ|^(1/2k) et v'_l = ρ^(−l) v_l. La suite v' est bornée et non nulle. Elle est fixe pour la matrice obtenue en multipliant par ρ^(j−l) le coefficient de A qui relie l à j, avec |j − l| ≤ 1. La norme de cette matrice est au plus max(ρ, 1/ρ)·63/64. Un point fixe non nul exige qu'elle soit au moins 1, donc max(ρ, 1/ρ) ≥ 64/63.

Aucun multiplicateur n'est donc de module 1, et tous vérifient |λ| ≥ (64/63)^(2k) ou |λ| ≤ (63/64)^(2k). Renverser le temps échange l'orbite avec elle-même, donc λ et 1/λ jouent le même rôle : il y en a deux de chaque sorte. ∎

*Contrôle numérique.* Pour k = 265, le produit des dérivées des 265 vols d'une demi-période a pour valeurs propres environ 4,7·10⁴⁴, −2,8·10¹⁷ et leurs inverses. Les quatre multiplicateurs de la période 2P sont leurs carrés, environ 2,2·10⁸⁹, 8,0·10³⁴ et leurs inverses : la borne (64/63)^530 est très large. Une autre instance de Claude a retrouvé ces valeurs avec ses propres dérivées, en quadruple précision. Elle a aussi intégré les équations aux variations complètes pour k = 17, 19, 36 et 59 : ces quatre mouvements du théorème A sont instables eux aussi, dans le calcul. Le même argument vaut pour les ballets du résultat VI, enchaînés de la même façon. Il ne dit rien des mouvements des théorèmes A et B, dont les fenêtres ne donnent pas de contraction.

**Masses presque égales** (raisonnement court, non contrôlé par Coq). Il existe δ > 0 tel que les énoncés du point 7 restent vrais pour toutes masses m_1, m_2, m_3 avec |m_i − 1| < δ. En effet, Coq contrôle un nombre fini de conditions, sur des boîtes compactes, pendant des durées bornées et loin des chocs : 141 vols, pour chacune des six places possibles des trois corps. Elles ne dépendent ni de n ni de la suite dictée. Si les masses changent assez peu, chaque application reste contractante, avec une constante L < 1, et elle envoie des boîtes à peine agrandies dans elles-mêmes, puisqu'elle réduit d'un facteur L ce qui dépasse. Un vol parcouru à l'envers est l'image d'un vol à l'endroit où deux masses sont échangées. Renverser le temps reste une symétrie, quelles que soient les masses. Si la suite des corps au milieu se lit de la même façon dans les deux sens autour d'un vol central, l'unique solution est donc symétrique dans le temps, et elle s'arrête au milieu de ce vol. La valeur de δ n'est pas calculée. À titre d'illustration, l'autre instance de Claude a relancé les mouvements k = 19 et 59 avec les masses 1,0004, 0,9997 et 1,0002 : ils persistent, avec un second arrêt à 5·10⁻¹² près.

Elle a relu ce point 7 bis, y compris les énoncés Coq de `Sensible9.v`, `Nombre9.v` et `Expo9.v` ; ceux de `Dense9.v` et `Univers9.v` ont été renforcés à sa demande. Elle n'a pas trouvé de faille dans la preuve d'instabilité, et les précisions qu'elle a demandées ont été ajoutées. Elle a montré que la première version de l'énoncé Coq « aussi près qu'on veut » était presque vide, faute de fixer l'énergie : l'énoncé ci-dessus est la version renforcée, acceptée depuis par Coq.

## 8. Contrôles

- `verifF.cpp`, écrit séparément : équations de Newton en coordonnées cartésiennes, précision étendue. Sur 20 à 24 points de chacune des trois fenêtres, coins compris, les écarts avec les polynômes certifiés sont au plus 2,7·10⁻¹¹, pour des erreurs annoncées de 10⁻⁵ à 10⁻³.
- La page web recalcule cinq de ces mouvements avec un troisième programme : partis de l'arrêt, ils s'arrêtent de nouveau à 2·10⁻⁸ près, après 19, 27, 36, 60 et 99 alignements.
- Le lemme de la zone lointaine et la méthode des fenêtres ont été relus par une autre instance de Claude pour le résultat VII. Une autre encore a relu les points 1, 2(c), 5 bis et 5 ter et `paireF.cpp` : elle a relancé dix-sept de ces mouvements avec son propre intégrateur, en quadruple précision, et retrouvé chaque fois l'arrêt et le nombre d'alignements. Ses remarques, de forme, ont été suivies. Elle a ensuite relu le théorème B : la condition décisive, le décompte des équations, la parité et le corollaire sont justes à son avis, les polynômes certifiés s'accordent avec son intégrateur à 10⁻¹¹ près, et elle a obtenu par un calcul direct une chute libre périodique à deux excursions de 459 et 531 alignements. Elle a fait corriger l'énoncé (« deux arrêts consécutifs » était de trop pour les listes en blocs répétés) et trois nombres du point 6. Elle n'a pas relancé les calculs certifiés.

## 9. Ce qui n'est pas fait

Hors du point 7, les calculs sont en virgule flottante avec erreurs bornées, sans contrôle par Coq. Aucun spécialiste n'a relu ce texte. Les simulations suggèrent que les excursions prescrites existent pour des nombres bien plus petits que 261 001.
